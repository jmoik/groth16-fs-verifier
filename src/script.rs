//! The verifier script.
//!
//! The script checks `e(-A, B) e(alpha, beta) e(vk_x, gamma) e(C, delta) = 1`
//! for one public input, with `vk_x = IC0 + input IC1`. It never multiplies
//! in Fp12; see the README for the argument. In outline:
//!
//! 1. Hash the witness into a SHA256 chain and derive the challenges `rho`
//!    (from everything but the quotient) and `z` (from everything).
//! 2. Check the public input is below `r`, the points are on their curves,
//!    and prepare the comb table for `vk_x`.
//! 3. Run the Miller loop on three affine G2 walks (`gamma` at `vk_x`,
//!    `delta` at `C`, `B` at `-A`). Each step takes one hinted inverse, which
//!    in the first 51 tangent steps also serves one round of the `vk_x` comb. The running product is kept
//!    at `z` and `-z`; at each group boundary it is folded into an
//!    accumulator against the hinted class.
//! 4. Check the batched identity `acc = z P12(z) Q(z^2)`, that `B`'s walk
//!    ends at the x-coordinate of `psi^3(B)` (G2 membership) and that the comb
//!    ends on the claimed `vk_x`.
//!
//! Main stack in the loop, deepest first:
//!   `vk_x (2)`, the comb data (66), `RHS`, `C` (13), `F0, F1, F2`, `T0, T1, T2`, `P+`, `P-`
//! with
//!   `C     = rho, z, z^2, z^4, z^6, z^8, z^10, Cp, Cm, TP, TM, z^3, U z^3`
//!   `F     = xP z, U xP z, yP, Q (4)`, the read-only items of a pair
//!   `T     = the pair's current point (4)`, the deepest one stepped next
//! where `U = z^6 - 9` (the value of `u` at `z`), `Cp/Cm` the residue
//! witness's class at `z` and `-z`, `TP/TM` the fixed tail factor at `z` and
//! `-z`, `P+ / P-` the running product at `z` and `-z`, `Q` the walk's base
//! and `T` its current point. The altstack holds the unused hints, then the
//! accumulator `acc`, then the comb accumulator `y, x`.

use ark_bn254::{Bn254, Fr, G1Projective};
use ark_ff::Field;
use ark_ec::pairing::Pairing;
use ark_ec::{AffineRepr, CurveGroup};
use ark_groth16::VerifyingKey;
use num_bigint::BigUint;
use num_traits::{One, Zero};

use crate::field::{self, g1, g2, p, r, ATE_NAF};
use crate::opcodes::*;
use crate::poly;
use crate::program::{fp2_lin, fp2_mul, fp2_mul_conj, fp2_sum, push_index, push_number, Fp2V, Program, Term, Terms, V};

pub(crate) const C_LEN: usize = 13;
pub(crate) const BLOCK: usize = 11;
pub(crate) const STATE: usize = C_LEN + 3 * BLOCK + 2;

/// A program whose inputs are below `p`, except those in `wide`, which are
/// below `2p`.
fn bounded(inputs: usize, wide: &[usize]) -> (Program, Vec<V>) {
    let p = p();
    let mut bounds = vec![&p - 1u32; inputs];
    for index in wide {
        bounds[*index] = &p * 2u32;
    }
    Program::with_bounds(bounds)
}

// ---------------------------------------------------------------------------
// Walk steps.

/// A walk step on the top pair block. Program inputs, deepest first:
/// `z^3, U z^3, block, block, P+, P-, block, inv`, where `inv` is the inverse
/// of the block's entry in the step's [`inverse_program`].
pub(crate) struct PairProgram {
    pub(crate) program: Program,
    outputs: Vec<V>,
    /// The line `yP - slope xP w + c0 w^3`: `slope.0, slope.1, c0.0, c0.1`.
    pub(crate) line: [V; 4],
    pub(crate) next: [V; 4],
    /// The inputs that hold the walk's base `Q` and its inverse.
    pub(crate) q: [V; 4],
    pub(crate) inv: V,
}

/// Read-only items of a block: `xP z, U xP z, yP, Q (4)`.
pub(crate) const FIXED: usize = BLOCK - 4;
/// The pair items: the read-only items of the three pairs, then their
/// current points `T` (4 each), the deepest `T` next to be stepped.
pub(crate) const T_REGION: usize = 3 * FIXED;
/// Program inputs: `z^3, U z^3`, the pair items, `P+, P-, inv`.
pub(crate) const PAIR_INPUTS: usize = 2 + 3 * BLOCK + 2 + 1;
/// Index of the stepped walk's current point `T`.
pub(crate) const PAIR_T: usize = 2 + T_REGION;

/// An affine walk step `T <- T + T'` with slope `numerator / denominator`,
/// where `numerator * conj(denominator)` is `quotient` and `inv` is the
/// inverse of the denominator's norm (times 3/2 for a tangent). `others` is
/// `-xT - xT'`. The running product is multiplied by the line at `z` and `-z`.
fn pair_program(
    pair: usize,
    quotient: impl Fn(&mut Program, [Fp2V; 2], [Fp2V; 2]) -> Fp2V,
    others: impl Fn([Fp2V; 2], [Fp2V; 2]) -> Vec<Terms>,
) -> PairProgram {
    let p_index = 2 + 3 * BLOCK;
    let p = p();
    let mut bounds = vec![&p - 1u32; PAIR_INPUTS];
    bounds[p_index] = &p * 2u32;
    bounds[p_index + 1] = &p * 2u32;
    for k in 0..3 {
        bounds[2 + k * FIXED + 2] = y_bias() + &p;
    }
    // z^3 is stored plus p, so that odd needs no bias.
    bounds[0] = &p * 2u32;
    let (mut program, inputs) = Program::with_bounds(bounds);
    for k in 0..3 {
        program.set_floor(inputs[2 + k * FIXED + 2], y_bias() - &p);
    }
    program.set_floor(inputs[0], p.clone());
    let (z3, uz3) = (inputs[0], inputs[1]);
    let (p_plus, p_minus) = (inputs[p_index], inputs[p_index + 1]);
    let b = &inputs[2 + pair * FIXED..2 + (pair + 1) * FIXED];
    let (xz, uxz, y_p) = (b[0], b[1], b[2]);
    let q = [(b[3], b[4]), (b[5], b[6])];
    let t = [
        (inputs[PAIR_T], inputs[PAIR_T + 1]),
        (inputs[PAIR_T + 2], inputs[PAIR_T + 3]),
    ];
    let inv = inputs[PAIR_INPUTS - 1];
    let [x, y] = t;

    let m = quotient(&mut program, t, q);
    let slope = (
        program.sop_pinned(vec![(1, Term::Mul(m.0, inv))]),
        program.sop_pinned(vec![(1, Term::Mul(m.1, inv))]),
    );
    let mut parts = vec![fp2_mul(slope, slope, 1)];
    parts.extend(others(t, q));
    let nx = fp2_sum(&mut program, parts, true);
    // c0.1 carries a multiple of p large enough that ny needs no bias.
    let (mut re, mut im) = fp2_mul(slope, x, 1);
    re.push((-1, Term::Lin(y.0)));
    im.extend([(1, Term::Const((BigUint::one() << 510) / &p * &p)), (-1, Term::Lin(y.1))]);
    let c0 = fp2_sum(&mut program, vec![(re, im)], false);
    let ny = fp2_sum(&mut program, vec![fp2_lin(c0, 1), fp2_mul(slope, nx, -1)], true);
    // The line at z is yP + odd and at -z is yP - odd.
    let odd = program.sop_pinned(
        vec![
            (-1, Term::Mul(slope.0, xz)),
            (-1, Term::Mul(slope.1, uxz)),
            (1, Term::Mul(c0.0, z3)),
            (1, Term::Mul(c0.1, uz3)),
        ],
    );
    let at_z = program.sop(vec![(1, Term::Lin(y_p)), (1, Term::Lin(odd))], true);
    let at_minus_z = program.sop(vec![(1, Term::Lin(y_p)), (-1, Term::Lin(odd))], true);
    let next_plus = program.sop(vec![(1, Term::Mul(p_plus, at_z))], true);
    let next_minus = program.sop(vec![(1, Term::Mul(p_minus, at_minus_z))], true);

    let mut outputs = inputs[..PAIR_T].to_vec();
    outputs.extend(&inputs[PAIR_T + 4..p_index]);
    outputs.extend([nx.0, nx.1, ny.0, ny.1, next_plus, next_minus]);
    PairProgram {
        program,
        outputs,
        q: [b[3], b[4], b[5], b[6]],
        inv,
        line: [slope.0, slope.1, c0.0, c0.1],
        next: [nx.0, nx.1, ny.0, ny.1],
    }
}

/// The multiple of p that each pair's `yP` carries, so that `yP - odd` needs
/// no bias.
fn y_bias() -> BigUint {
    p() * 2u32
}

/// Tangent step `T <- 2T`: slope `3 x^2 / (2 y) = x^2 conj(y) * (3/2) / |y|^2`.
fn double_program(pair: usize) -> PairProgram {
    pair_program(
        pair,
        |program, [x, y], _| {
            let x2 = fp2_sum(program, vec![fp2_mul(x, x, 1)], true);
            fp2_sum(program, vec![fp2_mul_conj(x2, y)], true)
        },
        |[x, _], _| vec![fp2_lin(x, -2)],
    )
}

/// Chord step `T <- T + sign Q`: slope `(yT - sign yQ) conj(xT - xQ) / |xT - xQ|^2`.
fn add_program(sign: i64, pair: usize) -> PairProgram {
    pair_program(
        pair,
        |program, [x, y], [qx, qy]| {
            let d = fp2_sum(program, vec![fp2_lin(x, 1), fp2_lin(qx, 1)], false);
            let n = fp2_sum(program, vec![fp2_lin(y, 1), fp2_lin(qy, -sign)], false);
            fp2_sum(program, vec![fp2_mul_conj(n, d)], true)
        },
        |[x, _], [qx, _]| vec![fp2_lin(x, -1), fp2_lin(qx, 1)],
    )
}

/// `3/2`, the tangent slope's constant, which a tangent's derived inverses
/// carry: the script multiplies the hint by it in a step with a comb round,
/// and the hint `(3/2) / (n0 n1 n2)` carries it in the other tangent steps.
pub(crate) fn tangent_scale() -> BigUint {
    (p() + 3u32) / 2u32
}

/// Main-stack items of a comb round between its two halves:
/// `x, y, ex, n1, d1, d2, D` (see [`comb_first_program`]).
pub(crate) const COMB_ITEMS: usize = 7;

/// The inverses of a step from one hinted inverse: `h = 1 / (n0 n1 n2 n3)`
/// with a comb round, else `1 / (n0 n1 n2)` (chord) or `(3/2) / (n0 n1 n2)`
/// (tangent).
/// Inputs: the three blocks, `P+, P-`, the comb round's items, its
/// denominator `n3`, and `h`. Outputs: the blocks, `P+, P-`, the comb items,
/// `1 / n3`, the inverse for each block (deepest block first), and `h` times
/// the norms, which the script compares with one (with 3/2 in a tangent step
/// without a comb round). `n` is `|yT|^2` for a
/// tangent and `|xT - xQ|^2` for a chord, and a tangent's block inverses carry
/// the slope's factor 3/2.
pub(crate) fn inverse_program(chord: bool, comb: bool) -> (Program, Vec<V>) {
    let base = 3 * BLOCK + 2;
    let count = base + if comb { COMB_ITEMS + 2 } else { 1 };
    let wide: Vec<usize> = if comb {
        vec![base - 2, base - 1, base + 3, base + 4]
    } else {
        vec![base - 2, base - 1]
    };
    let (mut program, inputs) = bounded(count, &wide);
    let h = inputs[count - 1];
    let norms: Vec<V> = (0..3)
        .map(|k| {
            let (q, t) = (&inputs[k * FIXED..], &inputs[T_REGION + 4 * k..]);
            let (d0, d1) = if chord {
                (
                    program.sop(vec![(1, Term::Lin(t[0])), (1, Term::Lin(q[3]))], false),
                    program.sop(vec![(1, Term::Lin(t[1])), (1, Term::Lin(q[4]))], false),
                )
            } else {
                (t[2], t[3])
            };
            program.sop_pinned(vec![(1, Term::Mul(d0, d0)), (1, Term::Mul(d1, d1))])
        })
        .collect();
    let n01 = program.sop_pinned(vec![(1, Term::Mul(norms[0], norms[1]))]);
    // Without a comb round, a tangent's hint already carries 3/2.
    let scaled = if chord || !comb {
        h
    } else {
        program.sop(vec![(1, Term::MulConst(h, tangent_scale()))], true)
    };
    if !comb {
        // h = 1 / (n0 n1 n2); check = scaled n0 n1 n2, which is 1 or 3/2.
        let t = program.sop_pinned(vec![(1, Term::Mul(scaled, norms[2]))]);
        let i0 = program.sop_pinned(vec![(1, Term::Mul(t, norms[1]))]);
        let i1 = program.sop_pinned(vec![(1, Term::Mul(t, norms[0]))]);
        let i2 = program.sop_pinned(vec![(1, Term::Mul(scaled, n01))]);
        let check = program.sop_pinned(vec![(1, Term::Mul(t, n01))]);
        let mut outputs = inputs[..count - 1].to_vec();
        outputs.extend([i0, i1, i2, check]);
        return (program, outputs);
    }
    let n3 = inputs[count - 2];
    let n012 = program.sop(vec![(1, Term::Mul(n01, norms[2]))], true);
    let comb_inverse = program.sop_pinned(vec![(1, Term::Mul(h, n012))]);
    let u = program.sop_pinned(vec![(1, Term::Mul(scaled, n3))]);
    let t = program.sop_pinned(vec![(1, Term::Mul(u, norms[2]))]);
    let i0 = program.sop_pinned(vec![(1, Term::Mul(t, norms[1]))]);
    let i1 = program.sop_pinned(vec![(1, Term::Mul(t, norms[0]))]);
    let i2 = program.sop_pinned(vec![(1, Term::Mul(u, n01))]);
    let check = program.sop_pinned(vec![(1, Term::Mul(comb_inverse, n3))]);
    let mut outputs = inputs[..count - 2].to_vec();
    outputs.extend([comb_inverse, i0, i1, i2, check]);
    (program, outputs)
}

// ---------------------------------------------------------------------------
// The vk_x comb.

/// One public input is split into five rows of 51 bits, and one column of
/// the rows indexes a 32-entry table: 51 rounds, one in each of the first 51
/// tangent steps.
pub(crate) const ROWS: usize = 5;
pub(crate) const BITS: usize = 51;
/// Stored table entries: the other half are their negatives.
const ENTRIES: usize = 1 << (ROWS - 1);
/// Main-stack items of the comb data: the packed rows `M`, the table, the mask.
const COMB_DATA: usize = 2 + 2 * ENTRIES;
/// Distance in bits between two rows in `M`.
const SPACING: usize = BITS + 1;

/// First half of a comb round `T <- 2T + E` for the affine accumulator
/// `T = (x, y)` and table entry `E`, computed as `(T + E) + T` with one
/// inversion. Inputs: `x, y, ex, ey`. Outputs: `x, y, ex, n1, d1, d2, D, d1 D`
/// with `n1 = ey - y`, `d1 = ex - x`, `d2 = d1^2` and
/// `D = n1^2 - (2x + ex) d2 = d1^2 (x(T + E) - x)`.
pub(crate) fn comb_first_program() -> (Program, Vec<V>) {
    // The table entries are pushed plus p, so n1 and d1 need no bias.
    let p = p();
    let (mut program, inputs) = Program::with_bounds(vec![&p - 1u32, &p - 1u32, &p * 2u32, &p * 2u32]);
    program.set_floor(inputs[2], p.clone());
    program.set_floor(inputs[3], p);
    let (x, y, ex, ey) = (inputs[0], inputs[1], inputs[2], inputs[3]);
    let n1 = program.sop(vec![(1, Term::Lin(ey)), (-1, Term::Lin(y))], false);
    let d1 = program.sop(vec![(1, Term::Lin(ex)), (-1, Term::Lin(x))], false);
    let d2 = program.sop_pinned(vec![(1, Term::Mul(d1, d1))]);
    let s = program.sop(vec![(2, Term::Lin(x)), (1, Term::Lin(ex))], false);
    let big_d = program.sop_pinned(vec![(1, Term::Mul(n1, n1)), (-1, Term::Mul(s, d2))]);
    let product = program.sop_pinned(vec![(1, Term::Mul(d1, big_d))]);
    (program, vec![x, y, ex, n1, d1, d2, big_d, product])
}

/// Second half of a comb round. Inputs: the comb items, `i = 1 / (d1 D)` and
/// the step's three block inverses, which pass through. Outputs: those
/// inverses and `2T + E`.
///
/// With `l1 = n1 / d1` and `l2 = -l1 - 2 y d2 / D`, the result is
/// `x3 = l2^2 - l1^2 + ex`, `y3 = l2 (x - x3) - y`.
pub(crate) fn comb_second_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(COMB_ITEMS + 1 + 3, &[3, 4]);
    let (x, y, ex, n1, d1, d2, big_d, i) = (
        inputs[0], inputs[1], inputs[2], inputs[3], inputs[4], inputs[5], inputs[6], inputs[7],
    );
    let i1 = program.sop(vec![(1, Term::Mul(i, big_d))], true);
    let i2 = program.sop(vec![(1, Term::Mul(i, d1))], true);
    let l1 = program.sop_pinned(vec![(1, Term::Mul(n1, i1))]);
    let w = program.sop(vec![(1, Term::Mul(y, d2))], true);
    // k = -(l1 + l2), so x3 = l2^2 - l1^2 + ex = k (2 l1 + k) + ex and
    // y3 = l2 (x - x3) - y = (l1 + k)(x3 - x) - y.
    let k = program.sop_pinned(vec![(2, Term::Mul(w, i2))]);
    let s = program.sop(vec![(2, Term::Lin(l1)), (1, Term::Lin(k))], false);
    let x3 = program.sop_pinned(vec![(1, Term::Mul(k, s)), (1, Term::Lin(ex))]);
    let a = program.sop(vec![(1, Term::Lin(l1)), (1, Term::Lin(k))], false);
    let dx = program.sop(vec![(1, Term::Lin(x3)), (-1, Term::Lin(x))], false);
    let y3 = program.sop_pinned(vec![(1, Term::Mul(a, dx)), (-1, Term::Lin(y))]);
    let mut outputs = inputs[COMB_ITEMS + 1..].to_vec();
    outputs.extend([x3, y3]);
    (program, outputs)
}

// ---------------------------------------------------------------------------
// Running product, group boundaries and tail.

/// `psi(x, y) = (conj(x) cx, conj(y) cy)` as terms.
fn psi_terms(point: [Fp2V; 2]) -> [Terms; 2] {
    let constants = field::psi_constants();
    std::array::from_fn(|i| {
        let ((a0, a1), c) = (point[i], &constants[i]);
        // (a0 - a1 u)(c0 + c1 u) = (a0 c0 + a1 c1) + (a0 c1 - a1 c0) u
        (
            vec![
                (1, Term::MulConst(a0, c[0].clone())),
                (1, Term::MulConst(a1, c[1].clone())),
            ],
            vec![
                (1, Term::MulConst(a0, c[1].clone())),
                (-1, Term::MulConst(a1, c[0].clone())),
            ],
        )
    })
}

/// Replace each pair's `Q` by `psi(Q)`. Inputs and outputs: the pair items,
/// `P+, P-`.
pub(crate) struct PsiProgram {
    pub(crate) program: Program,
    outputs: Vec<V>,
    pub(crate) image: [[V; 4]; 3],
}

fn psi_program() -> PsiProgram {
    let (mut program, inputs) = bounded(3 * BLOCK + 2, &[3 * BLOCK, 3 * BLOCK + 1]);
    let mut outputs = inputs.clone();
    let image = std::array::from_fn(|k| {
        let b = &inputs[k * FIXED..];
        let [tx, ty] = psi_terms([(b[3], b[4]), (b[5], b[6])]);
        let x = fp2_sum(&mut program, vec![tx], true);
        let y = fp2_sum(&mut program, vec![ty], true);
        let image = [x.0, x.1, y.0, y.1];
        outputs[k * FIXED + 3..k * FIXED + 7].copy_from_slice(&image);
        image
    });
    PsiProgram {
        program,
        outputs,
        image,
    }
}

/// `P+ <- P+^2, P- <- P-^2`.
fn square_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(2, &[0, 1]);
    let a = program.sop(vec![(1, Term::Mul(inputs[0], inputs[0]))], true);
    let b = program.sop(vec![(1, Term::Mul(inputs[1], inputs[1]))], true);
    (program, vec![a, b])
}

/// Multiply the running product by two of `Cp, Cm, TP, TM`: `picks` are the
/// offsets from `Cp` of the factors for `P+` and `P-`.
fn factor_program(picks: [usize; 2]) -> (Program, Vec<V>) {
    let count = 6 + 3 * BLOCK + 2;
    let (mut program, inputs) = bounded(count, &[count - 2, count - 1]);
    let a = program.sop(vec![(1, Term::Mul(inputs[count - 2], inputs[picks[0]]))], true);
    let b = program.sop(vec![(1, Term::Mul(inputs[count - 1], inputs[picks[1]]))], true);
    let mut outputs = inputs[..count - 2].to_vec();
    outputs.extend([a, b]);
    (program, outputs)
}

/// Close a group against the next hint. Inputs: `C, blocks, P+, P-`, the comb
/// accumulator (2), `acc`, `g`. Outputs: `C, blocks, P+, P-`, the comb
/// accumulator, `acc`.
///
/// `acc <- acc rho + P+ (G - z) - P- (G + z)` with `G = g(z^2)`, and the next
/// group starts from `P+ = G + z`, `P- = G - z`.
fn group_end_program() -> (Program, Vec<V>) {
    let count = STATE + 3 + 6;
    let (mut program, inputs) = bounded(count, &[STATE - 2, STATE - 1]);
    let (rho, z) = (inputs[0], inputs[1]);
    let (p_plus, p_minus, acc) = (inputs[STATE - 2], inputs[STATE - 1], inputs[STATE + 2]);
    let g = &inputs[STATE + 3..];
    let mut terms = vec![(1, Term::Lin(g[0]))];
    for k in 1..6 {
        terms.push((1, Term::Mul(g[k], inputs[1 + k])));
    }
    let value = program.sop_pinned(terms);
    let next_plus = program.sop(vec![(1, Term::Lin(value)), (1, Term::Lin(z))], false);
    let next_minus = program.sop(vec![(1, Term::Lin(value)), (-1, Term::Lin(z))], false);
    let next_acc = program.sop(
        vec![
            (1, Term::Mul(acc, rho)),
            (1, Term::Mul(p_plus, next_minus)),
            (-1, Term::Mul(p_minus, next_plus)),
        ],
        true,
    );
    let mut outputs = inputs[..STATE - 2].to_vec();
    outputs.extend([next_plus, next_minus, inputs[STATE], inputs[STATE + 1], next_acc]);
    (program, outputs)
}

// ---------------------------------------------------------------------------
// Verifying key.

/// The verifying-key data the script is compiled for.
pub(crate) struct Key {
    pub(crate) gamma: [BigUint; 4],
    pub(crate) delta: [BigUint; 4],
    /// The class of the Miller value of `(alpha, beta)`.
    pub(crate) alpha_beta: [BigUint; 6],
    /// `table[d] = H + (the sum of the comb bases selected by the bits of d)`.
    pub(crate) table: Vec<[BigUint; 2]>,
    /// The comb's starting point `S`.
    pub(crate) start: [BigUint; 2],
}

impl Key {
    pub(crate) fn new(vk: &VerifyingKey<Bn254>) -> Self {
        assert_eq!(
            vk.gamma_abc_g1.len(),
            2,
            "the script takes one public input: fold the others into IC0 first"
        );
        let fixed = Bn254::multi_miller_loop([vk.alpha_g1], [vk.beta_g2]).0;
        let (table, start) = comb_constants(vk);
        Self {
            gamma: g2(&vk.gamma_g2),
            delta: g2(&vk.delta_g2),
            alpha_beta: poly::class(&poly::from_fq12(&fixed)),
            table,
            start,
        }
    }
}

/// The comb table and starting point.
///
/// The rows of the input select among `2^(i BITS) IC1`, one per row. The comb
/// starts at `S` and runs `T <- 2T + table[d]` once per column. Every entry
/// carries `H = -(the sum of the bases) / 2`, so entry `2^ROWS - 1 - d` is the
/// negative of entry `d` and only half the table is stored. `S` solves
/// `2^BITS S + (2^BITS - 1) H = IC0`, so the `BITS` rounds end on `vk_x`. An
/// exceptional case of the affine rounds needs a known relation between `IC0`
/// and `IC1`.
fn comb_constants(vk: &VerifyingKey<Bn254>) -> (Vec<[BigUint; 2]>, [BigUint; 2]) {
    let ic1 = vk.gamma_abc_g1[1].into_group();
    let bases: Vec<G1Projective> =
        (0..ROWS).map(|row| ic1 * Fr::from(BigUint::one() << (row * BITS))).collect();
    // H = -(sum of the bases) / 2: entry 2^ROWS - 1 - d is then -entry d.
    let h = -bases.iter().sum::<G1Projective>() * Fr::from(2u32).inverse().unwrap();
    let shift = Fr::from(BigUint::one() << BITS);
    let start = (vk.gamma_abc_g1[0].into_group() - h * (shift - Fr::from(1u32))) * shift.inverse().unwrap();
    let table = (0..ENTRIES)
        .map(|index| {
            let mut acc = h;
            for (bit, base) in bases.iter().enumerate() {
                if index & (1 << bit) != 0 {
                    acc += base;
                }
            }
            assert!(!acc.is_zero(), "comb table entry must not be infinity");
            g1(&acc.into_affine())
        })
        .collect();
    (table, g1(&start.into_affine()))
}

// ---------------------------------------------------------------------------
// Setup and final checks.

/// On-curve residues. Inputs: `B (4), A (2), C (2), vk_x (2)` and the comb
/// data; outputs: the inputs, then `yB^2 - xB^3` (two limbs), `yA^2 - xA^3`,
/// `yC^2 - xC^3`.
fn curve_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(10 + COMB_DATA, &[]);
    let (bx, by) = ((inputs[0], inputs[1]), (inputs[2], inputs[3]));
    let bx2 = fp2_sum(&mut program, vec![fp2_mul(bx, bx, 1)], true);
    let b = fp2_sum(&mut program, vec![fp2_mul(by, by, 1), fp2_mul(bx2, bx, -1)], true);
    // (y^2 - x^3) xi, which is 3 on the twist y^2 = x^3 + 3 / xi.
    let re = program.sop(vec![(9, Term::Lin(b.0)), (-1, Term::Lin(b.1))], true);
    let im = program.sop(vec![(1, Term::Lin(b.0)), (9, Term::Lin(b.1))], true);
    let mut outputs = inputs.clone();
    outputs.extend([re, im]);
    for (x, y) in [(inputs[4], inputs[5]), (inputs[6], inputs[7])] {
        let x2 = program.sop(vec![(1, Term::Mul(x, x))], true);
        outputs.push(program.sop(vec![(1, Term::Mul(y, y)), (-1, Term::Mul(x2, x))], true));
    }
    (program, outputs)
}

fn constant(program: &mut Program, value: &BigUint) -> V {
    program.sop(vec![(1, Term::Const(value.clone()))], false)
}

fn copy(program: &mut Program, value: V) -> V {
    program.sop(vec![(1, Term::Lin(value))], false)
}

/// Build the loop state. Inputs: `z, z^2, Q(z^2), rho, gc (6), B (4), A (2),
/// C (2), vk_x (2)` and the comb data. Outputs: `vk_x`, the comb data, `RHS`,
/// then the state described above, with the blocks in the order gamma (at
/// `vk_x`), delta (at `C`), `B` (at `-A`).
fn setup_program(key: &Key) -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(20 + COMB_DATA, &[]);
    let (z, z2, quotient, rho) = (inputs[0], inputs[1], inputs[2], inputs[3]);
    let gc = &inputs[4..10];
    let b = &inputs[10..14];
    let (ax, ay, cx, cy, vx, vy) = (
        inputs[14], inputs[15], inputs[16], inputs[17], inputs[18], inputs[19],
    );

    // powers[k] = z^(2k + 2)
    let z4 = program.sop_pinned(vec![(1, Term::Mul(z2, z2))]);
    let z6 = program.sop_pinned(vec![(1, Term::Mul(z2, z4))]);
    let z8 = program.sop_pinned(vec![(1, Term::Mul(z4, z4))]);
    let z10 = program.sop_pinned(vec![(1, Term::Mul(z4, z6))]);
    let powers = [z2, z4, z6, z8, z10];
    let z3 = program.sop_pinned(vec![(1, Term::Mul(z, z2))]);
    let u = program.sop_pinned(vec![(1, Term::Lin(z6)), (-1, Term::Const(BigUint::from(9u32)))]);
    let uz3 = program.sop_pinned(vec![(1, Term::Mul(u, z3))]);
    // RHS = z P12(z) Q(z^2)
    let modulus_at_z = program.sop_pinned(vec![
        (1, Term::Mul(z6, z6)),
        (-18, Term::Lin(z6)),
        (1, Term::Const(BigUint::from(82u32))),
    ]);
    let scaled = program.sop_pinned(vec![(1, Term::Mul(z, modulus_at_z))]);
    let rhs = program.sop_pinned(vec![(1, Term::Mul(scaled, quotient))]);

    // The residue witness's class at z^2, and c, conj(c) at z.
    let mut terms = vec![(1, Term::Lin(gc[0]))];
    for k in 1..6 {
        terms.push((1, Term::Mul(gc[k], powers[k - 1])));
    }
    let gc_value = program.sop_pinned(terms);
    let c_plus = program.sop_pinned(vec![(1, Term::Lin(gc_value)), (1, Term::Lin(z))]);
    let c_minus = program.sop_pinned(vec![(1, Term::Lin(gc_value)), (-1, Term::Lin(z))]);

    // Tower coordinates a_k = (gc_k + 9 gc_{k+3}) + gc_{k+3} u of the class.
    let tower: Vec<Fp2V> = (0..3)
        .map(|k| {
            (
                program.sop(vec![(1, Term::Lin(gc[k])), (9, Term::Lin(gc[k + 3]))], false),
                gc[k + 3],
            )
        })
        .collect();
    // The tower coordinates of the class of c^(p^n): the Frobenius maps the
    // coordinate a_k of a class to frobenius_class_constant(n, k) a_k^(p^n).
    // c^(p^3) is c^(p^2) mapped once more, since the p^2 constants lie in Fp.
    let frobenius_map = |program: &mut Program, (a0, a1): Fp2V, n: u32, k: usize| -> Fp2V {
        let sign = if n % 2 == 1 { -1 } else { 1 };
        let c = field::frobenius_class_constant(n, k);
        let mut re = Vec::new();
        let mut im = Vec::new();
        if !c[0].is_zero() {
            re.push((1, Term::MulConst(a0, c[0].clone())));
            im.push((sign, Term::MulConst(a1, c[0].clone())));
        }
        if !c[1].is_zero() {
            re.push((-sign, Term::MulConst(a1, c[1].clone())));
            im.push((1, Term::MulConst(a0, c[1].clone())));
        }
        (program.sop_pinned(re), program.sop_pinned(im))
    };
    let first: Vec<Fp2V> = (0..3).map(|k| frobenius_map(&mut program, tower[k], 1, k)).collect();
    let second: Vec<Fp2V> = (0..3).map(|k| frobenius_map(&mut program, tower[k], 2, k)).collect();
    let third: Vec<Fp2V> = (0..3).map(|k| frobenius_map(&mut program, second[k], 1, k)).collect();
    // H_n = h_n(z^2) for the class h_n + w of c^(p^n).
    let frobenius: Vec<V> = [first, second, third]
        .iter()
        .map(|coordinates| {
            let terms = coordinates
                .iter()
                .enumerate()
                .map(|(k, &(re, im))| {
                    let coordinate = program.sop_pinned(vec![(1, Term::Lin(re)), (1, Term::Mul(im, u))]);
                    match k {
                        0 => (1, Term::Lin(coordinate)),
                        _ => (1, Term::Mul(coordinate, powers[k - 1])),
                    }
                })
                .collect();
            program.sop_pinned(terms)
        })
        .collect();
    let mut terms = vec![(1, Term::Const(key.alpha_beta[0].clone()))];
    for k in 1..6 {
        terms.push((1, Term::MulConst(powers[k - 1], key.alpha_beta[k].clone())));
    }
    let fixed = program.sop_pinned(terms);
    // Tail factor (K + w) conj(c^p) c^(p^2) conj(c^(p^3)) at z and -z.
    let tail = |program: &mut Program, at_z: i64| -> V {
        let mut acc = program.sop_pinned(vec![(1, Term::Lin(fixed)), (at_z, Term::Lin(z))]);
        for (value, sign) in frobenius.iter().zip([-1i64, 1, -1]) {
            let factor = program.sop(vec![(1, Term::Lin(*value)), (sign * at_z, Term::Lin(z))], false);
            acc = program.sop_pinned(vec![(1, Term::Mul(acc, factor))]);
        }
        acc
    };
    let tail_plus = tail(&mut program, 1);
    let tail_minus = tail(&mut program, -1);

    let z3_biased = program.sop(vec![(1, Term::Lin(z3)), (1, Term::Const(p()))], false);
    let mut outputs = inputs[18..].to_vec();
    outputs.extend([
        rhs, rho, z, z2, z4, z6, z8, z10, c_plus, c_minus, tail_plus, tail_minus, z3_biased, uz3,
    ]);
    let mut points = Vec::new();
    let mut block = |program: &mut Program, x: V, y: V, q: [V; 4], t: [V; 4]| {
        let xz = program.sop_pinned(vec![(1, Term::Mul(x, z))]);
        let uxz = program.sop_pinned(vec![(1, Term::Mul(u, xz))]);
        outputs.extend([xz, uxz, y]);
        outputs.extend(q);
        points.extend(t);
    };
    let claimed_y = program.sop(vec![(1, Term::Lin(vy)), (1, Term::Const(y_bias()))], false);
    let cy = program.sop(vec![(1, Term::Lin(cy)), (1, Term::Const(y_bias()))], false);
    // Each base Q is stored with its x-coordinate negated, so that chords add it.
    let negate =
        |program: &mut Program, v: V| program.sop(vec![(1, Term::Const(p())), (-1, Term::Lin(v))], false);
    for (point, x, y) in [(&key.gamma, vx, claimed_y), (&key.delta, cx, cy)] {
        let t: [V; 4] = std::array::from_fn(|i| constant(&mut program, &point[i]));
        let q = [
            negate(&mut program, t[0]),
            negate(&mut program, t[1]),
            copy(&mut program, t[2]),
            copy(&mut program, t[3]),
        ];
        block(&mut program, x, y, q, t);
    }
    let negated = program.sop(vec![(1, Term::Const(y_bias())), (-1, Term::Lin(ay))], false);
    let q = [negate(&mut program, b[0]), negate(&mut program, b[1]), b[2], b[3]];
    let t = [b[0], b[1], copy(&mut program, b[2]), copy(&mut program, b[3])];
    block(&mut program, ax, negated, q, t);
    outputs.extend(points);
    outputs.push(copy(&mut program, c_minus));
    outputs.push(copy(&mut program, c_plus));
    (program, outputs)
}

/// Final checks. Inputs: `vk_x`, the comb data, `RHS`, the state, the comb
/// accumulator, `acc`. Outputs: `acc rho + P+ - P-`, `RHS`, and six limbs that
/// are zero when the endpoint of the `B` walk is `-psi^3(B)` and the comb
/// accumulator is the claimed `vk_x`.
fn final_program() -> (Program, Vec<V>) {
    let base = 2 + COMB_DATA;
    let count = base + 1 + STATE + 3;
    let state = base + 1;
    let (mut program, inputs) = bounded(count, &[state + STATE - 2, state + STATE - 1]);
    let (rhs, rho) = (inputs[base], inputs[state]);
    let (p_plus, p_minus) = (inputs[state + STATE - 2], inputs[state + STATE - 1]);
    let (comb_x, comb_y, acc) = (inputs[count - 3], inputs[count - 2], inputs[count - 1]);
    let b = &inputs[state + C_LEN + 2 * FIXED..];
    let q = [(b[3], b[4]), (b[5], b[6])];
    let t = &inputs[state + C_LEN + T_REGION + 8..];
    let x = (t[0], t[1]);
    let total = program.sop_pinned(vec![
        (1, Term::Mul(acc, rho)),
        (1, Term::Lin(p_plus)),
        (-1, Term::Lin(p_minus)),
    ]);
    // Q has become psi^2(B) in the two post steps, so psi(Q) = psi^3(B). The
    // walk ends on x(psi^3(B)) exactly when it ends on -psi^3(B) or psi^3(B):
    // the first gives phi(B) = O, the second B = O (see the README, trick 7).
    // x - psi(Q).x, with Q's x-coordinate stored negated.
    let [mut tx, _] = psi_terms(q);
    tx.0.push((1, Term::Lin(x.0)));
    tx.1.push((1, Term::Lin(x.1)));
    let dx = fp2_sum(&mut program, vec![tx], true);
    let cx = program.sop_pinned(vec![(1, Term::Lin(comb_x)), (-1, Term::Lin(inputs[0]))]);
    let cy = program.sop_pinned(vec![(1, Term::Lin(comb_y)), (-1, Term::Lin(inputs[1]))]);
    (program, vec![total, rhs, dx.0, dx.1, cx, cy])
}

// ---------------------------------------------------------------------------
// Schedule.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Op {
    Square,
    Double,
    /// Multiply by the residue witness's class (conjugated for digit 1).
    Residue(i8),
    Add(i8),
    /// `Q <- psi(Q)`, then a chord step with `sign Q`.
    PostAdd(i8),
    GroupEnd,
    Tail,
}

/// Degrees in `w` of a class `g(w^2) + w` and of one step's three lines.
const CLASS_DEGREE: usize = 10;
const LINES_DEGREE: usize = 27;
const TAIL_DEGREE: usize = 4 * CLASS_DEGREE;

pub(crate) struct Schedule {
    pub(crate) ops: Vec<Op>,
    pub(crate) groups: usize,
    /// Number of coefficients of the quotient `Q`.
    pub(crate) quotient: usize,
}

/// The loop with a group boundary before every step that would push the
/// group's degree above `limit`.
fn schedule_with_limit(limit: usize) -> Schedule {
    let mut ops = Vec::new();
    let (mut degree, mut groups, mut max_degree, mut empty) = (CLASS_DEGREE, 0, 0, true);
    // Every factor has its terms of the other parity than its degree at
    // least 9 below it, so an even-degree relation has an odd part of
    // degree at most 9 below.
    let odd = |d: usize| if d % 2 == 0 { d - 9 } else { d };
    let close = |ops: &mut Vec<Op>, degree: &mut usize, max_degree: &mut usize| {
        ops.push(Op::GroupEnd);
        *max_degree = (*max_degree).max(odd(*degree + CLASS_DEGREE));
        *degree = CLASS_DEGREE;
    };
    for digit in ATE_NAF {
        let step = |degree: usize| {
            2 * degree
                + LINES_DEGREE
                + if digit != 0 {
                    CLASS_DEGREE + LINES_DEGREE
                } else {
                    0
                }
        };
        if !empty && step(degree) + CLASS_DEGREE > limit {
            close(&mut ops, &mut degree, &mut max_degree);
            groups += 1;
        }
        degree = step(degree);
        empty = false;
        ops.extend([Op::Square, Op::Double]);
        if digit != 0 {
            ops.extend([Op::Residue(digit), Op::Add(digit)]);
        }
    }
    let tail = 2 * LINES_DEGREE + TAIL_DEGREE;
    if degree + tail > limit {
        close(&mut ops, &mut degree, &mut max_degree);
        groups += 1;
    }
    max_degree = max_degree.max(odd(degree + tail));
    ops.extend([Op::PostAdd(1), Op::PostAdd(-1), Op::Tail]);
    Schedule {
        ops,
        groups,
        quotient: (max_degree - 13) / 2 + 1,
    }
}

impl Schedule {
    /// The cheapest schedule. A group costs one 193-byte item and about 22 WU
    /// of execution; a quotient coefficient costs one 33-byte item and about
    /// 3 WU.
    pub(crate) fn new() -> Self {
        let schedule = (100..600)
            .map(schedule_with_limit)
            .min_by_key(|schedule| 215 * schedule.groups + 36 * schedule.quotient)
            .unwrap();
        let tangents = schedule.ops.iter().filter(|op| matches!(op, Op::Double)).count();
        assert!(tangents >= BITS, "at most one comb round per tangent step");
        schedule
    }

    /// Whether each witness item above the quotient, deepest first, enters the
    /// transcript. Step inverses and the claimed vk_x are fixed by the hashed
    /// items, so they are not hashed.
    pub(crate) fn hashed(&self) -> Vec<bool> {
        let mut out = vec![true; PROOF_ITEMS - 2];
        out.extend([false, false]);
        for op in &self.ops {
            match op {
                Op::Double | Op::Add(_) | Op::PostAdd(_) => out.push(false),
                Op::GroupEnd => out.push(true),
                _ => {}
            }
        }
        out
    }
}

/// Witness items between the quotient and the hints:
/// `gc (6), B (4), A (2), C (2)`, the public input and `vk_x (2)`.
pub(crate) const PROOF_ITEMS: usize = 6 + 4 + 2 + 2 + 1 + 2;

// ---------------------------------------------------------------------------
// Script.

/// The step programs, one per pair.
pub(crate) struct Fragments {
    pub(crate) double: [PairProgram; 3],
    pub(crate) add: [[PairProgram; 3]; 2],
    pub(crate) psi: PsiProgram,
}

impl Fragments {
    pub(crate) fn new() -> Self {
        Self {
            double: std::array::from_fn(double_program),
            add: [1, -1].map(|sign| std::array::from_fn(|pair| add_program(sign, pair))),
            psi: psi_program(),
        }
    }

    pub(crate) fn add(&self, sign: i8) -> &[PairProgram; 3] {
        &self.add[if sign > 0 { 0 } else { 1 }]
    }
}

fn compiled(program: &(Program, Vec<V>)) -> Vec<u8> {
    program.0.compile(&program.1)
}

/// A labelled byte range of the script.
#[derive(Clone, Debug)]
pub struct Part {
    pub start: usize,
    pub end: usize,
    pub label: &'static str,
}

#[derive(Default)]
struct Builder {
    out: Vec<u8>,
    parts: Vec<Part>,
}

impl Builder {
    fn part(&mut self, label: &'static str, emit: impl FnOnce(&mut Vec<u8>)) {
        let start = self.out.len();
        emit(&mut self.out);
        self.parts.push(Part {
            start,
            end: self.out.len(),
            label,
        });
    }
}

/// Check that the public input is a canonical scalar, pack its rows into one
/// number `M`, one row every `SPACING` bits, and push the table (entry 0
/// nearest the top) and the column mask.
///
/// `[input, x, y] -> [x, y, M, table, mask]`
fn comb_data(out: &mut Vec<u8>, key: &Key) {
    push_index(out, 2);
    out.push(OP_ROLL);
    out.push(OP_DUP);
    push_number(out, &r());
    out.extend([OP_LESSTHAN, OP_VERIFY]);
    // Spread the rows: each pass moves the rows above row `i` up by one bit,
    // k + ((k >> s) << s) with s = i bits + i - 1.
    for row in 1..ROWS {
        let shift = row * BITS + row - 1;
        out.push(OP_DUP);
        push_index(out, shift);
        out.push(OP_RSHIFT);
        push_index(out, shift);
        out.extend([OP_LSHIFT, OP_ADD]);
    }
    // M << 1, so the masked column reduces to twice the table index.
    out.push(OP_2MUL);
    for entry in key.table.iter().rev() {
        push_number(out, &(&entry[0] + p()));
        push_number(out, &(&entry[1] + p()));
    }
    let mask = (0..ROWS).fold(BigUint::zero(), |acc, i| acc + (BigUint::one() << (SPACING * i + 1)));
    push_number(out, &mask);
}

/// Push the table entry of a comb column on top of the accumulator `x, y`,
/// which sits `above` items over the comb data.
///
/// The column's bits of `2M` are masked and reduced modulo `2^SPACING - 2`,
/// where `2^SPACING = 2`, which yields twice the table index `Σ 2^i b_i`.
/// The entry is selected by `OP_PICK` with a computed depth.
fn comb_select(out: &mut Vec<u8>, column: usize, above: usize) {
    push_index(out, above + 3 + 2 * ENTRIES);
    out.push(OP_PICK);
    push_index(out, column);
    out.push(OP_RSHIFT);
    push_index(out, above + 3);
    out.extend([OP_PICK, OP_AND]);
    push_number(out, &((BigUint::one() << SPACING) - 2u32));
    out.push(OP_MOD);
    // Index d >= ENTRIES selects the negative of entry 2 ENTRIES - 1 - d.
    out.push(OP_DUP);
    push_index(out, 2 * ENTRIES);
    out.extend([OP_GREATERTHANOREQUAL, OP_TUCK, OP_IF]);
    push_index(out, 2 * (2 * ENTRIES - 1));
    out.extend([OP_SWAP, OP_SUB, OP_ENDIF]);
    push_index(out, above + 6);
    out.extend([OP_ADD, OP_DUP, OP_PICK, OP_SWAP, OP_1SUB, OP_PICK, OP_ROT, OP_IF]);
    push_number(out, &(p() * 3u32));
    out.extend([OP_SWAP, OP_SUB, OP_ENDIF]);
}

/// The verifier script for a verifying key with one public input. It leaves
/// one true item.
///
/// Witness, deepest first: the quotient `Q` (highest coefficient first),
/// `gc (6), B (4), A (2), C (2)`, the public input, `vk_x (2)`, then the hints
/// in the order the script uses them: one inverse per walk step and one item
/// of six 32-byte coefficients per group.
pub fn verifier_script(vk: &VerifyingKey<Bn254>) -> Vec<u8> {
    labelled_script(vk).0
}

/// [`verifier_script`] with its parts labelled.
pub fn labelled_script(vk: &VerifyingKey<Bn254>) -> (Vec<u8>, Vec<Part>) {
    let key = Key::new(vk);
    let schedule = Schedule::new();
    let fragments = Fragments::new();
    let p = p();
    let mut s = Builder::default();

    // Transcript: h <- SHA256(item || h) from the top of the stack down; the
    // items move to the altstack. rho is the chain before the quotient, z the
    // chain after it.
    s.part("transcript", |out| {
        let absorb = [OP_OVER, OP_TOALTSTACK, OP_CAT, OP_SHA256];
        out.push(OP_0);
        for hashed in schedule.hashed().into_iter().rev() {
            if hashed {
                out.extend(absorb);
            } else {
                out.extend([OP_SWAP, OP_TOALTSTACK]);
            }
        }
        out.extend([OP_DUP, OP_TOALTSTACK]);
        for _ in 0..schedule.quotient {
            out.extend(absorb);
        }
    });
    // z, z^2, then Q(z^2) by Horner from the altstack, then rho.
    s.part("challenges", |out| {
        push_number(out, &p);
        out.push(OP_MOD);
        out.extend([OP_DUP, OP_DUP, OP_MUL]);
        push_number(out, &p);
        out.push(OP_MOD);
        // Two coefficients per reduction: acc z^4 + q z^2 + q'.
        out.extend([OP_DUP, OP_DUP, OP_MUL]);
        push_number(out, &p);
        out.push(OP_MOD);
        out.push(OP_FROMALTSTACK);
        let steps = schedule.quotient - 1;
        for _ in 0..steps / 2 {
            out.extend([OP_OVER, OP_MUL, OP_FROMALTSTACK, OP_3, OP_PICK, OP_MUL, OP_ADD]);
            out.extend([OP_FROMALTSTACK, OP_ADD]);
            push_number(out, &p);
            out.push(OP_MOD);
        }
        out.push(OP_NIP);
        if steps % 2 == 1 {
            out.extend([OP_OVER, OP_MUL, OP_FROMALTSTACK, OP_ADD]);
            push_number(out, &p);
            out.push(OP_MOD);
        }
        out.push(OP_FROMALTSTACK);
        push_number(out, &p);
        out.push(OP_MOD);
        for _ in 0..PROOF_ITEMS {
            out.push(OP_FROMALTSTACK);
        }
    });
    // [z, z^2, Q, rho, gc, B, A, C, input, vk_x]
    s.part("public input and comb table", |out| {
        comb_data(out, &key);
        // The accumulator and the comb accumulator, on top of the hints.
        push_number(out, &key.start[0]);
        push_number(out, &key.start[1]);
        out.extend([OP_0, OP_TOALTSTACK, OP_TOALTSTACK, OP_TOALTSTACK]);
    });
    s.part("curve checks", |out| {
        out.extend(compiled(&curve_program()));
        out.extend([OP_3, OP_EQUALVERIFY, OP_3, OP_EQUALVERIFY]);
        out.extend([OP_NOT, OP_VERIFY, OP_3, OP_EQUALVERIFY]);
    });
    s.part("setup", |out| out.extend(compiled(&setup_program(&key))));

    let square = compiled(&square_program());
    // A positive digit multiplies by conj(c) = gc - w.
    let residue = [
        compiled(&factor_program([1, 0])),
        compiled(&factor_program([0, 1])),
    ];
    let tail = compiled(&factor_program([2, 3]));
    let group_end = compiled(&group_end_program());
    let comb_first = compiled(&comb_first_program());
    let comb_second = compiled(&comb_second_program());
    let inverse = compiled(&inverse_program(false, true));
    let inverse_nc = [
        compiled(&inverse_program(false, false)),
        compiled(&inverse_program(true, false)),
    ];
    let pairs = |programs: &[PairProgram; 3]| programs.each_ref().map(|pair| pair.program.compile(&pair.outputs));
    let double = pairs(&fragments.double);
    let add = fragments.add.each_ref().map(pairs);
    let psi = fragments.psi.program.compile(&fragments.psi.outputs);

    // A walk step starts with a comb round and one hinted inverse for the
    // round and the three pairs. The derived inverses wait on the altstack.
    let mut column = BITS;
    let mut step = |s: &mut Builder, chord: bool, label: &'static str, fragment: &[Vec<u8>; 3]| {
        if !chord && column > 0 {
            column -= 1;
            s.part("vk_x comb", |out| {
                out.extend([OP_FROMALTSTACK, OP_FROMALTSTACK]);
                comb_select(out, column, 1 + STATE);
                out.extend(&comb_first);
            });
            s.part("step inverses", |out| {
                out.extend([OP_FROMALTSTACK, OP_FROMALTSTACK, OP_SWAP, OP_TOALTSTACK]);
                out.extend(&inverse);
                out.extend([OP_1, OP_EQUALVERIFY]);
            });
            s.part("vk_x comb", |out| {
                out.extend(&comb_second);
                out.extend([OP_TOALTSTACK; 5]);
            });
        } else {
            s.part("step inverses", |out| {
                // The comb accumulator and acc sit over the hint.
                out.extend([OP_FROMALTSTACK; 4]);
                out.extend([OP_SWAP, OP_TOALTSTACK].repeat(3));
                out.extend(&inverse_nc[chord as usize]);
                if chord {
                    out.push(OP_1);
                } else {
                    push_number(out, &tangent_scale());
                }
                out.push(OP_EQUALVERIFY);
                out.extend([OP_TOALTSTACK; 3]);
            });
        }
        s.part(label, |out| {
            for pair in fragment {
                out.push(OP_FROMALTSTACK);
                out.extend(pair);
            }
        });
    };
    for op in &schedule.ops {
        match *op {
            Op::Square => s.part("squarings", |out| out.extend(&square)),
            Op::Double => step(&mut s, false, "tangent steps", &double),
            Op::Residue(digit) => s.part("residue factors", |out| {
                out.extend(&residue[if digit > 0 { 0 } else { 1 }])
            }),
            Op::Add(sign) => step(&mut s, true, "chord steps", &add[if sign > 0 { 0 } else { 1 }]),
            Op::PostAdd(sign) => {
                s.part("psi", |out| out.extend(&psi));
                step(&mut s, true, "chord steps", &add[if sign > 0 { 0 } else { 1 }]);
            }
            Op::GroupEnd => s.part("group boundaries", |out| {
                // The six class coefficients arrive as one item of 32-byte limbs.
                out.extend([OP_FROMALTSTACK; 4]);
                for limb in 1..6 {
                    out.push(OP_DUP);
                    push_index(out, 32);
                    out.extend([OP_LEFT, OP_SWAP]);
                    push_index(out, 32 * (6 - limb));
                    out.push(OP_RIGHT);
                }
                out.extend(&group_end);
                out.extend([OP_TOALTSTACK; 3]);
            }),
            Op::Tail => s.part("tail factors", |out| out.extend(&tail)),
        }
    }
    assert_eq!(column, 0);

    s.part("final checks", |out| {
        out.extend([OP_FROMALTSTACK; 3]);
        let (last, outputs) = final_program();
        out.extend(last.compile(&outputs));
        // The four differences are reduced, so their sum is zero only if each is.
        out.extend([OP_ADD, OP_ADD, OP_ADD, OP_NOT, OP_VERIFY, OP_EQUAL]);
    });
    (s.out, s.parts)
}
