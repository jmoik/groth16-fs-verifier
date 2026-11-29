//! The spender's side: the witness for a proof.

use ark_bn254::{Bn254, Fq12, Fr, G1Affine};
use ark_ec::pairing::Pairing;
use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::Field;
use ark_groth16::{Proof, VerifyingKey};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use sha2::{Digest, Sha256};

use crate::field::{fr, g1, g2, invert, item, p};
use crate::poly::{self, Poly};
use crate::residue::residue_witness;
use crate::program::{Program, V};
use crate::script::{
    comb_first_program, comb_second_program, inverse_program, Fragments, Key, Op, PairProgram, PsiProgram,
    Schedule, BITS, BLOCK, COMB_ITEMS, FIXED, PAIR_INPUTS, PAIR_T, ROWS, T_REGION,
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
    /// The group relations, each of which must lie in Fp6 modulo `P12`.
    pub relations: Vec<Poly>,
}

/// The witness that spends [`crate::verifier_script`] for `proof` and `input`.
pub fn witness(vk: &VerifyingKey<Bn254>, proof: &Proof<Bn254>, input: &Fr) -> Witness {
    prove(vk, proof, &fr(*input), None, None, None)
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
    /// The script stores `Q` with its x-coordinate negated.
    fn new([x, y]: [BigUint; 2], t: [BigUint; 4]) -> Self {
        let p = p();
        let q = [(&p - &t[0]) % &p, (&p - &t[1]) % &p, t[2].clone(), t[3].clone()];
        Self { x, y, q, t }
    }

    /// Run a step fragment on this pair with its inverse: the line as a
    /// polynomial in `w`, and the walk moves on.
    fn step(&mut self, fragment: &PairProgram, inverse: &BigUint) -> Poly {
        let p = p();
        let mut inputs = vec![BigUint::zero(); PAIR_INPUTS + if fragment.dx.is_some() { 2 } else { 0 }];
        for (input, q) in fragment.q.iter().zip(&self.q) {
            inputs[input.0] = q.clone();
        }
        inputs[PAIR_T..PAIR_T + 4].clone_from_slice(&self.t);
        if let Some(dx) = fragment.dx {
            inputs[dx[0].0] = &self.t[0] + &self.q[0];
            inputs[dx[1].0] = &self.t[1] + &self.q[1];
        }
        inputs[fragment.inv.0] = inverse.clone();
        let values = fragment.program.eval(&inputs);
        let l0 = &values[fragment.slope[0].0];
        let l1 = &values[fragment.slope[1].0];
        let (c0, c1) = if let Some(c) = fragment.c0 {
            (values[c[0].0].clone(), values[c[1].0].clone())
        } else {
            let re = (l0 * &self.t[0] + &p * &p - l1 * &self.t[1] + &p - &self.t[2]) % &p;
            let im = (l0 * &self.t[1] + l1 * &self.t[0] + &p - &self.t[3]) % &p;
            (re, im)
        };
        let negated = [(&p - l0) % &p, (&p - l1) % &p];
        let mut line = vec![self.y.clone()];
        poly::add_fp2_term(&mut line, [&negated[0], &negated[1]], 1, &self.x);
        poly::add_fp2_term(&mut line, [&c0, &c1], 3, &BigUint::one());
        self.t = std::array::from_fn(|i| values[fragment.next[i].0].clone());
        line
    }

}

/// `Q <- psi(Q)` for every pair.
fn psi(pairs: &mut [Pair], fragment: &PsiProgram) {
    for pair in pairs.iter_mut() {
        let values = fragment.program.eval(&pair.q);
        pair.q = std::array::from_fn(|i| values[fragment.image[i].0].clone());
    }
}

/// Run `program` on `inputs` and return its outputs.
fn run((program, outputs): &(Program, Vec<V>), inputs: &[BigUint]) -> Vec<BigUint> {
    let values = program.eval(inputs);
    outputs.iter().map(|output| values[output.0].clone()).collect()
}

/// The spender's side of the comb: the accumulator `T`, the next column, and
/// the script's two halves of a round.
struct Comb {
    x: BigUint,
    y: BigUint,
    /// The input's rows, lowest first.
    rows: Vec<BigUint>,
    column: usize,
    table: Vec<[BigUint; 2]>,
    first: (Program, Vec<V>),
    second: (Program, Vec<V>),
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
            first: comb_first_program(),
            second: comb_second_program(),
        }
    }

    /// The next round's items `x, y, ex, n1, d1, d2, D, d1 D` (see
    /// `comb_first_program`); `d1 D` is its denominator.
    fn first(&self) -> Vec<BigUint> {
        let index = (0..ROWS)
            .filter(|row| self.rows[*row].bit(self.column as u64 - 1))
            .fold(0, |acc, row| acc | 1 << row);
        // Entries past the table are the negatives of its entries.
        let entries = self.table.len();
        let negate = index >= entries;
        let index = if negate { 2 * entries - 1 - index } else { index };
        let [ex, mut ey] = self.table[index].clone();
        if negate {
            ey = p() - ey;
        }
        run(&self.first, &[self.x.clone(), self.y.clone(), ex, ey])
    }

    /// Run the next round with the inverse of its denominator.
    fn round(&mut self, inverse: &BigUint) {
        let mut inputs = self.first();
        inputs[COMB_ITEMS] = inverse.clone();
        inputs.resize(COMB_ITEMS + 4, BigUint::zero());
        let [.., x3, y3] = &run(&self.second, &inputs)[..] else {
            unreachable!()
        };
        (self.x, self.y) = (x3.clone(), y3.clone());
        self.column -= 1;
    }
}

/// The hinted inverse `h` of a step, each pair's inverse and the comb round's
/// inverse, from the script's inverse program, or `None` when a denominator
/// is zero.
fn step_inverses(
    program: &(Program, Vec<V>),
    pairs: &[Pair],
    comb: Option<&BigUint>,
) -> Option<(BigUint, Vec<BigUint>, BigUint)> {
    let base = 3 * BLOCK + 2;
    let count = base + if comb.is_some() { COMB_ITEMS + 2 } else { 1 };
    let mut inputs = vec![BigUint::zero(); count];
    for (k, pair) in pairs.iter().enumerate() {
        inputs[k * FIXED + 3..k * FIXED + 7].clone_from_slice(&pair.q);
        inputs[T_REGION + 4 * k..T_REGION + 4 * k + 4].clone_from_slice(&pair.t);
    }
    if let Some(comb) = comb {
        inputs[count - 2] = comb.clone();
    }
    // With h = 1, the program's check is the product of the denominators.
    inputs[count - 1] = BigUint::one();
    let first = run(program, &inputs);
    let check = first.last().unwrap();
    if check.is_zero() {
        return None;
    }
    let h = invert(check);
    inputs[count - 1] = h.clone();
    let out = run(program, &inputs);
    let n = out.len();
    if comb.is_some() {
        Some((h, out[n - 4..n - 1].to_vec(), out[n - 5].clone()))
    } else {
        Some((h, vec![out[n - 8].clone(), out[n - 5].clone(), out[n - 2].clone()], BigUint::zero()))
    }
}

fn absorb(state: &mut Vec<u8>, item: &[u8]) {
    let mut hash = Sha256::new();
    hash.update(item);
    hash.update(&*state);
    *state = hash.finalize().to_vec();
}

fn pack_limbs(limbs: &[BigUint]) -> Vec<u8> {
    limbs
        .iter()
        .flat_map(|c| {
            let mut bytes = c.to_bytes_le();
            bytes.resize(32, 0);
            bytes
        })
        .collect()
}

/// The witness for `input`. `residue` overrides the residue witness `c` (a
/// false statement has none), and `claimed` the `vk_x` the spender claims and
/// the `gamma` walk uses; the comb still runs on `input`. `last_class`
/// overrides the class at the last group boundary.
pub(crate) fn prove(
    vk: &VerifyingKey<Bn254>,
    proof: &Proof<Bn254>,
    input: &BigUint,
    residue: Option<Fq12>,
    claimed: Option<G1Affine>,
    last_class: Option<[BigUint; 6]>,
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
    let mut hints: Vec<Vec<u8>> = Vec::new();
    let mut group_hs: Vec<BigUint> = Vec::new();
    let mut relations: Vec<Poly> = Vec::new();
    let multiply = |current: &mut Poly, value: &mut Poly, factor: &Poly| {
        *current = poly::mul(current, factor);
        *value = poly::reduce(&poly::mul(value, factor));
    };
    let mut comb = Comb::new(&key, input);
    let inverse = [inverse_program(false), inverse_program(true)];
    let mut walk = |pairs: &mut Vec<Pair>,
                    group_hs: &mut Vec<BigUint>,
                    current: &mut Poly,
                    value: &mut Poly,
                    fragment: &[PairProgram; 3],
                    chord: bool| {
        let (hint, inverses) = if !chord {
            let denominator = comb.first()[COMB_ITEMS].clone();
            let (hint, inverses, comb_inverse) = step_inverses(&inverse[0], pairs, Some(&denominator))
                .expect("a walk of a point of order r has no exceptional step");
            comb.round(&comb_inverse);
            (hint, inverses)
        } else {
            let (hint, inverses, _) = step_inverses(&inverse[1], pairs, None)
                .expect("a walk of a point of order r has no exceptional step");
            (hint, inverses)
        };
        group_hs.push(hint);
        for ((pair, inverse), fragment) in pairs.iter_mut().zip(&inverses).zip(fragment) {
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
                &mut group_hs,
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
                &mut group_hs,
                &mut current,
                &mut value,
                fragments.add(digit),
                true,
            ),
            Op::PostAdd(sign) => {
                psi(&mut pairs, &fragments.psi);
                walk(
                    &mut pairs,
                    &mut group_hs,
                    &mut current,
                    &mut value,
                    fragments.add(sign),
                    true,
                )
            }
            Op::GroupEnd => {
                hints.push(pack_limbs(&group_hs));
                group_hs.clear();
                let hint = match &last_class {
                    Some(class) if relations.len() + 1 == schedule.groups => class.clone(),
                    _ => poly::class(&value),
                };
                relations.push(poly::mul(&current, &poly::class_poly(&hint, -1)));
                current = poly::class_poly(&hint, 1);
                value = current.clone();
                hints.push(pack_limbs(&hint));
            }
            Op::Tail => {
                multiply(&mut current, &mut value, &poly::class_poly(&key.alpha_beta, 1));
                for (n, sign) in [(1, -1i8), (2, 1), (3, -1)] {
                    let class = poly::class(&poly::from_fq12(&residue.frobenius_map(n)));
                    multiply(&mut current, &mut value, &poly::class_poly(&class, sign));
                }
            }
        }
    }
    hints.push(pack_limbs(&group_hs));
    relations.push(current);
    assert_eq!([comb.x, comb.y], g1(&comb_result), "the comb ends on vk_x");
    let mut consistent = relations.iter().all(|relation| {
        poly::reduce(relation)
            .iter()
            .skip(1)
            .step_by(2)
            .all(Zero::is_zero)
    });

    let b_coords = g2(&proof.b);
    let a_coords = g1(&proof.a);
    let c_coords = g1(&proof.c);
    let mut ba = Vec::with_capacity(6);
    ba.extend_from_slice(&b_coords);
    ba.extend_from_slice(&a_coords);
    let mut stack: Vec<Vec<u8>> = vec![
        pack_limbs(&gc),
        pack_limbs(&ba),
        pack_limbs(&c_coords),
        item(input),
    ];
    stack.extend(g1(&vkx).iter().map(item));
    stack.extend(hints);
    let mut state = Vec::new();
    for (entry, hashed) in stack.iter().zip(schedule.hashed()).rev() {
        if hashed {
            absorb(&mut state, entry);
        }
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
    while coefficients.last().is_some_and(Zero::is_zero) {
        coefficients.pop();
    }
    assert!(coefficients.len() <= schedule.quotient);
    coefficients.resize(schedule.quotient, BigUint::zero());

    let rev: Vec<BigUint> = coefficients.into_iter().rev().collect();
    let mut witness: Vec<Vec<u8>> = Vec::with_capacity(1 + rev.len() / 6 + stack.len());
    witness.push(pack_limbs(&rev[..2]));
    for chunk in rev[2..].chunks_exact(6) {
        witness.push(pack_limbs(chunk));
    }
    witness.extend(stack);
    Witness {
        stack: witness,
        consistent,
        relations,
    }
}
