//! The spender's side: the witness for a proof.

use ark_bn254::{Bn254, Fq12, Fr, G1Affine};
use ark_ec::pairing::Pairing;
use ark_ec::{AffineRepr, CurveGroup};
use ark_groth16::{Proof, VerifyingKey};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use sha2::{Digest, Sha256};

use crate::field::{self, fr, g1, g2, invert, item, p, sub_mod};
use crate::poly::{self, Poly};
use crate::residue::residue_witness;
use crate::script::{
    tangent_scale, Fragments, Key, Op, PairProgram, PsiProgram, Schedule, BITS, BLOCK, PAIR_BLOCK,
    PAIR_INPUTS, ROWS,
};

/// `IC0 + input IC1`.
pub fn vk_x(vk: &VerifyingKey<Bn254>, input: &BigUint) -> G1Affine {
    (vk.gamma_abc_g1[1].mul_bigint(input.to_u64_digits()) + vk.gamma_abc_g1[0]).into_affine()
}

/// The key with its last public input fixed to `value`: `IC0` absorbs
/// `value IC_last`. A script for the folded key accepts only proofs with that
/// value.
pub fn fold_input(vk: &VerifyingKey<Bn254>, value: &Fr) -> VerifyingKey<Bn254> {
    let mut folded = vk.clone();
    let last = folded.gamma_abc_g1.pop().expect("a public input to fold");
    folded.gamma_abc_g1[0] = (last * *value + folded.gamma_abc_g1[0]).into_affine();
    folded
}

pub struct Witness {
    /// The stack items, deepest first.
    pub stack: Vec<Vec<u8>>,
    /// Whether every group relation and the batched identity hold exactly.
    pub consistent: bool,
}

/// The witness that spends [`crate::verifier_script`] for `proof` and `input`.
pub fn witness(vk: &VerifyingKey<Bn254>, proof: &Proof<Bn254>, input: &Fr) -> Witness {
    prove(vk, proof, &fr(*input), None, None)
}

/// One of the three Miller-loop pairs: `P = (x, y)` in G1 and the walk of `Q`
/// in G2, which is at `T`.
struct Pair {
    x: BigUint,
    y: BigUint,
    q: [BigUint; 4],
    t: [BigUint; 4],
}

impl Pair {
    fn new([x, y]: [BigUint; 2], q: [BigUint; 4]) -> Self {
        Self {
            x,
            y,
            t: q.clone(),
            q,
        }
    }

    /// This pair's entry in the step's batched inverse: `|yT|^2` for a
    /// tangent, `|xT - xQ|^2` for a chord.
    fn norm(&self, chord: bool) -> BigUint {
        let (d0, d1) = if chord {
            (sub_mod(&self.t[0], &self.q[0]), sub_mod(&self.t[1], &self.q[1]))
        } else {
            (self.t[2].clone(), self.t[3].clone())
        };
        (&d0 * &d0 + &d1 * &d1) % p()
    }

    /// Run a step fragment on this pair with its inverse: the line as a
    /// polynomial in `w`, and the walk moves on.
    fn step(&mut self, fragment: &PairProgram, inverse: &BigUint) -> Poly {
        let p = p();
        let mut inputs = vec![BigUint::zero(); PAIR_INPUTS];
        inputs[PAIR_BLOCK + 3..PAIR_BLOCK + 7].clone_from_slice(&self.q);
        inputs[PAIR_BLOCK + 7..PAIR_BLOCK + 11].clone_from_slice(&self.t);
        inputs[PAIR_BLOCK + 11] = inverse.clone();
        let values = fragment.program.eval(&inputs);
        let c: Vec<&BigUint> = fragment.line.iter().map(|value| &values[value.0]).collect();
        let negated = [(&p - c[0]) % &p, (&p - c[1]) % &p];
        let mut line = vec![self.y.clone()];
        poly::add_fp2_term(&mut line, [&negated[0], &negated[1]], 1, &self.x);
        poly::add_fp2_term(&mut line, [c[2], c[3]], 3, &BigUint::one());
        self.t = std::array::from_fn(|i| values[fragment.next[i].0].clone());
        line
    }

    fn psi(&mut self, fragment: &PsiProgram) {
        let mut inputs = vec![BigUint::zero(); 2 + BLOCK];
        inputs[5..9].clone_from_slice(&self.q);
        let values = fragment.program.eval(&inputs);
        self.q = std::array::from_fn(|i| values[fragment.image[i].0].clone());
    }
}

/// The spender's side of the comb: the accumulator `T` and the next column.
struct Comb {
    x: BigUint,
    y: BigUint,
    /// The input's rows, lowest first.
    rows: Vec<BigUint>,
    column: usize,
    table: Vec<[BigUint; 2]>,
}

impl Comb {
    fn new(key: &Key, input: &BigUint) -> Self {
        let low = (BigUint::one() << BITS) - 1u32;
        Self {
            x: key.start[0].clone(),
            y: key.start[1].clone(),
            rows: (0..ROWS).map(|row| (input >> (row * BITS)) & &low).collect(),
            column: BITS,
            table: key.table.clone(),
        }
    }

    /// `ex, n1, d1, d2, D` of the next round (see `comb_first_program`).
    fn first(&self) -> [BigUint; 5] {
        let p = p();
        let index = (0..ROWS)
            .filter(|row| self.rows[*row].bit(self.column as u64 - 1))
            .fold(0, |acc, row| acc | 1 << row);
        let [ex, ey] = &self.table[index];
        let n1 = sub_mod(ey, &self.y);
        let d1 = sub_mod(ex, &self.x);
        let d2 = &d1 * &d1 % &p;
        let d = sub_mod(&(&n1 * &n1 % &p), &((&self.x * 2u32 + ex) * &d2 % &p));
        [ex.clone(), n1, d1, d2, d]
    }

    /// The next round's denominator `d1 D`.
    fn denominator(&self) -> BigUint {
        let [_, _, d1, _, d] = self.first();
        d1 * d % p()
    }

    /// Run the next round with the inverse of its denominator.
    fn round(&mut self, inverse: &BigUint) {
        let p = p();
        let [ex, n1, d1, d2, d] = self.first();
        let l1 = &n1 * (inverse * &d % &p) % &p;
        let w = &self.y * &d2 % &p * (inverse * &d1 % &p) * 2u32 % &p;
        let l2 = sub_mod(&sub_mod(&BigUint::zero(), &l1), &w);
        let x3 = (sub_mod(&(&l2 * &l2 % &p), &(&l1 * &l1 % &p)) + ex) % &p;
        let y3 = sub_mod(&(&l2 * sub_mod(&self.x, &x3) % &p), &self.y);
        (self.x, self.y) = (x3, y3);
        self.column -= 1;
    }
}

/// The hinted inverse of a step, each pair's inverse and the comb round's
/// inverse, or `None` when a denominator is zero.
fn step_inverses(pairs: &[Pair], chord: bool, comb: &BigUint) -> Option<(BigUint, Vec<BigUint>, BigUint)> {
    let p = p();
    let scale = if chord { BigUint::one() } else { tangent_scale() };
    let norms: Vec<BigUint> = pairs.iter().map(|pair| pair.norm(chord)).collect();
    if comb.is_zero() || norms.iter().any(Zero::is_zero) {
        return None;
    }
    let product = norms.iter().fold(comb.clone(), |acc, n| acc * n % &p);
    Some((
        invert(&product),
        norms.iter().map(|n| invert(n) * &scale % &p).collect(),
        invert(comb),
    ))
}

fn absorb(state: &mut Vec<u8>, item: &[u8]) {
    let mut hash = Sha256::new();
    hash.update(&*state);
    hash.update(item);
    *state = hash.finalize().to_vec();
}

/// The witness for `input`. `residue` overrides the residue witness `c` (a
/// false statement has none), and `claimed` the `vk_x` the spender claims and
/// the `gamma` walk uses; the comb still runs on `input`.
pub(crate) fn prove(
    vk: &VerifyingKey<Bn254>,
    proof: &Proof<Bn254>,
    input: &BigUint,
    residue: Option<Fq12>,
    claimed: Option<G1Affine>,
) -> Witness {
    let p = p();
    let key = Key::new(vk);
    let schedule = Schedule::new();
    let fragments = Fragments::new();
    let comb_result = vk_x(vk, input);
    let vkx = claimed.unwrap_or(comb_result);
    let neg_a = -proof.a;

    let residue = residue.unwrap_or_else(|| {
        let f = Bn254::multi_miller_loop(
            [neg_a, vk.alpha_g1, vkx, proof.c],
            [proof.b, vk.beta_g2, vk.gamma_g2, vk.delta_g2],
        );
        residue_witness(&f.0).expect("a valid statement has a residue witness")
    });
    let gc = poly::class(&poly::from_fq12(&residue));

    let mut pairs = vec![
        Pair::new(g1(&vkx), g2(&vk.gamma_g2)),
        Pair::new(g1(&proof.c), g2(&vk.delta_g2)),
        Pair::new(g1(&neg_a), g2(&proof.b)),
    ];

    // `current` is the group's unreduced product; `value` is the Miller value
    // modulo P12.
    let start = poly::class_poly(&gc, -1);
    let (mut current, mut value) = (start.clone(), start);
    let mut hints: Vec<BigUint> = Vec::new();
    let mut relations: Vec<Poly> = Vec::new();
    let multiply = |current: &mut Poly, value: &mut Poly, factor: &Poly| {
        *current = poly::mul(current, factor);
        *value = poly::reduce(&poly::mul(value, factor));
    };
    let mut comb = Comb::new(&key, input);
    let mut walk = |pairs: &mut Vec<Pair>,
                    hints: &mut Vec<BigUint>,
                    current: &mut Poly,
                    value: &mut Poly,
                    fragment: &PairProgram,
                    chord: bool| {
        let (hint, inverses, comb_inverse) = step_inverses(pairs, chord, &comb.denominator())
            .expect("a walk of a point of order r has no exceptional step");
        comb.round(&comb_inverse);
        hints.push(hint);
        for (pair, inverse) in pairs.iter_mut().zip(&inverses) {
            let line = pair.step(fragment, inverse);
            multiply(current, value, &line);
        }
    };
    for op in &schedule.ops {
        match *op {
            Op::Square => {
                current = poly::mul(&current, &current);
                value = poly::reduce(&poly::mul(&value, &value));
            }
            Op::Double => walk(
                &mut pairs,
                &mut hints,
                &mut current,
                &mut value,
                &fragments.double,
                false,
            ),
            Op::Residue(digit) => {
                multiply(&mut current, &mut value, &poly::class_poly(&gc, -digit));
            }
            Op::Add(digit) => walk(
                &mut pairs,
                &mut hints,
                &mut current,
                &mut value,
                fragments.add(digit),
                true,
            ),
            Op::PostAdd(sign) => {
                for pair in pairs.iter_mut() {
                    pair.psi(&fragments.psi);
                }
                walk(
                    &mut pairs,
                    &mut hints,
                    &mut current,
                    &mut value,
                    fragments.add(sign),
                    true,
                )
            }
            Op::GroupEnd => {
                let hint = poly::class(&value);
                relations.push(poly::mul(&current, &poly::class_poly(&hint, -1)));
                current = poly::class_poly(&hint, 1);
                value = current.clone();
                hints.extend(hint);
            }
            Op::Tail => {
                multiply(&mut current, &mut value, &poly::class_poly(&key.alpha_beta, 1));
                // The classes of c^(p^n), from the tower coordinates of gc.
                for (n, sign) in [(1u32, -1i8), (2, 1), (3, -1)] {
                    let mut class: [BigUint; 6] = std::array::from_fn(|_| BigUint::zero());
                    for k in 0..3 {
                        let a = [(&gc[k] + &gc[k + 3] * 9u32) % &p, gc[k + 3].clone()];
                        let a = if n % 2 == 1 {
                            [a[0].clone(), (&p - &a[1]) % &p]
                        } else {
                            a
                        };
                        let h = field::fp2_mul(&a, &field::frobenius_class_constant(n, k));
                        class[k] = (&h[0] + &p * 9u32 - &h[1] * 9u32) % &p;
                        class[k + 3] = h[1].clone();
                    }
                    multiply(&mut current, &mut value, &poly::class_poly(&class, sign));
                }
            }
        }
    }
    relations.push(current);
    assert_eq!([comb.x, comb.y], g1(&comb_result), "the comb ends on vk_x");
    assert_eq!(hints.len(), schedule.hint_items());
    let mut consistent = relations.iter().all(|relation| {
        poly::reduce(relation)
            .iter()
            .skip(1)
            .step_by(2)
            .all(Zero::is_zero)
    });

    let mut stack: Vec<Vec<u8>> = gc.iter().map(item).collect();
    stack.extend(g2(&proof.b).iter().map(item));
    stack.extend(g1(&proof.a).iter().map(item));
    stack.extend(g1(&proof.c).iter().map(item));
    stack.push(item(input));
    stack.extend(g1(&vkx).iter().map(item));
    stack.extend(hints.iter().map(item));
    let mut state = Vec::new();
    for entry in stack.iter().rev() {
        absorb(&mut state, entry);
    }
    let rho = BigUint::from_bytes_le(&state) % &p;

    // sum_j rho^(m-1-j) (E_j(w) - E_j(-w)) = w Q(w^2) P12(w)
    let mut total: Poly = Vec::new();
    for relation in &relations {
        let odd = poly::twice_odd_part(relation);
        let width = total.len().max(odd.len());
        total.resize(width, BigUint::zero());
        for (i, c) in total.iter_mut().enumerate() {
            *c = (&*c * &rho + odd.get(i).cloned().unwrap_or_default()) % &p;
        }
    }
    let (quotient, remainder) = poly::div_p12(&total, 1);
    consistent &= remainder.iter().all(Zero::is_zero);
    assert!(quotient.iter().skip(1).step_by(2).all(Zero::is_zero));
    let mut coefficients: Vec<BigUint> = quotient.iter().step_by(2).cloned().collect();
    assert!(coefficients.len() <= schedule.quotient);
    coefficients.resize(schedule.quotient, BigUint::zero());

    let mut witness: Vec<Vec<u8>> = coefficients.iter().rev().map(item).collect();
    witness.extend(stack);
    Witness {
        stack: witness,
        consistent,
    }
}
