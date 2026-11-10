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
//!    also serves one round of the `vk_x` comb. The running product is kept
//!    at `z` and `-z`; at each group boundary it is folded into an
//!    accumulator against the hinted class.
//! 4. Check the batched identity `acc = z P12(z) Q(z^2)`, that `B`'s walk
//!    ends on `-psi^3(B)` (G2 membership) and that the comb ends on the
//!    claimed `vk_x`.
//!
//! Main stack in the loop, deepest first:
//!   `vk_x (2)`, the comb data (18), `RHS`, `C` (13), three blocks of 11, `P+`, `P-`
//! with
//!   `C     = rho, z, z^2, z^4, z^6, z^8, z^10, Cp, Cm, TP, TM, z^3, U z^3`
//!   `block = xP z, U xP z, yP, Q (4), T (4)`
//! where `U = z^6 - 9` (the value of `u` at `z`), `Cp/Cm` the residue
//! witness's class at `z` and `-z`, `TP/TM` the fixed tail factor at `z` and
//! `-z`, `P+ / P-` the running product at `z` and `-z`, `Q` the walk's base
//! and `T` its current point. The altstack holds the unused hints, then the
//! accumulator `acc`, then the comb accumulator `y, x`.

use ark_bn254::{Bn254, G1Affine, G1Projective};
use ark_ec::pairing::Pairing;
use ark_ec::{AffineRepr, CurveGroup};
use ark_groth16::VerifyingKey;
use num_bigint::BigUint;
use num_traits::{One, Zero};

use crate::field::{self, g1, g2, p, r, ATE_NAF};
use crate::opcodes::*;
use crate::poly;
use crate::program::{fp2_lin, fp2_mul, fp2_mul_conj, fp2_sum, push_number, Fp2V, Program, Term, Terms, V};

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
}

pub(crate) const PAIR_INPUTS: usize = 2 + 2 * BLOCK + 2 + BLOCK + 1;
pub(crate) const PAIR_BLOCK: usize = 2 + 2 * BLOCK + 2;

/// An affine walk step `T <- T + T'` with slope `numerator / denominator`,
/// where `numerator * conj(denominator)` is `quotient` and `inv` is the
/// inverse of the denominator's norm (times 3/2 for a tangent). `others` is
/// `-xT - xT'`. The running product is multiplied by the line at `z` and `-z`.
fn pair_program(
    quotient: impl Fn(&mut Program, [Fp2V; 2], [Fp2V; 2]) -> Fp2V,
    others: impl Fn([Fp2V; 2], [Fp2V; 2]) -> Vec<Terms>,
) -> PairProgram {
    let (mut program, inputs) = bounded(PAIR_INPUTS, &[PAIR_BLOCK - 2, PAIR_BLOCK - 1]);
    let (z3, uz3) = (inputs[0], inputs[1]);
    let (p_plus, p_minus) = (inputs[PAIR_BLOCK - 2], inputs[PAIR_BLOCK - 1]);
    let b = &inputs[PAIR_BLOCK..];
    let (xz, uxz, y_p) = (b[0], b[1], b[2]);
    let q = [(b[3], b[4]), (b[5], b[6])];
    let t = [(b[7], b[8]), (b[9], b[10])];
    let inv = b[11];
    let [x, y] = t;

    let m = quotient(&mut program, t, q);
    let slope = (
        program.sop_pinned(vec![(1, Term::Mul(m.0, inv))]),
        program.sop_pinned(vec![(1, Term::Mul(m.1, inv))]),
    );
    let mut parts = vec![fp2_mul(slope, slope, 1)];
    parts.extend(others(t, q));
    let nx = fp2_sum(&mut program, parts, true);
    let c0 = fp2_sum(&mut program, vec![fp2_mul(slope, x, 1), fp2_lin(y, -1)], true);
    let ny = fp2_sum(&mut program, vec![fp2_lin(c0, 1), fp2_mul(slope, nx, -1)], true);
    // The line at z is yP + odd and at -z is yP - odd.
    let odd = program.sop(
        vec![
            (-1, Term::Mul(slope.0, xz)),
            (-1, Term::Mul(slope.1, uxz)),
            (1, Term::Mul(c0.0, z3)),
            (1, Term::Mul(c0.1, uz3)),
        ],
        false,
    );
    let at_z = program.sop(vec![(1, Term::Lin(y_p)), (1, Term::Lin(odd))], true);
    let at_minus_z = program.sop(vec![(1, Term::Lin(y_p)), (-1, Term::Lin(odd))], true);
    let next_plus = program.sop(vec![(1, Term::Mul(p_plus, at_z))], true);
    let next_minus = program.sop(vec![(1, Term::Mul(p_minus, at_minus_z))], true);

    let mut outputs = inputs[..PAIR_BLOCK - 2].to_vec();
    outputs.extend(&b[..7]);
    outputs.extend([nx.0, nx.1, ny.0, ny.1, next_plus, next_minus]);
    PairProgram {
        program,
        outputs,
        line: [slope.0, slope.1, c0.0, c0.1],
        next: [nx.0, nx.1, ny.0, ny.1],
    }
}

/// Tangent step `T <- 2T`: slope `3 x^2 / (2 y) = x^2 conj(y) * (3/2) / |y|^2`.
fn double_program() -> PairProgram {
    pair_program(
        |program, [x, y], _| {
            let x2 = fp2_sum(program, vec![fp2_mul(x, x, 1)], true);
            fp2_sum(program, vec![fp2_mul_conj(x2, y)], true)
        },
        |[x, _], _| vec![fp2_lin(x, -2)],
    )
}

/// Chord step `T <- T + sign Q`: slope `(yT - sign yQ) conj(xT - xQ) / |xT - xQ|^2`.
fn add_program(sign: i64) -> PairProgram {
    pair_program(
        |program, [x, y], [qx, qy]| {
            let d = fp2_sum(program, vec![fp2_lin(x, 1), fp2_lin(qx, -1)], false);
            let n = fp2_sum(program, vec![fp2_lin(y, 1), fp2_lin(qy, -sign)], false);
            fp2_sum(program, vec![fp2_mul_conj(n, d)], true)
        },
        |[x, _], [qx, _]| vec![fp2_lin(x, -1), fp2_lin(qx, -1)],
    )
}

/// `3/2`: a tangent's hinted inverse is `(3/2) / (n0 n1 n2 n3)`, so each
/// derived inverse carries the slope's constant.
pub(crate) fn tangent_scale() -> BigUint {
    (p() + 3u32) / 2u32
}

/// Main-stack items of a comb round between its two halves:
/// `x, y, ex, n1, d1, d2, D` (see [`comb_first_program`]).
const COMB_ITEMS: usize = 7;

/// The inverses of a step from one hinted inverse `h = 1 / (n0 n1 n2 n3)`.
/// Inputs: the three blocks, `P+, P-`, the comb round's items, its
/// denominator `n3`, and `h`. Outputs: the blocks, `P+, P-`, the comb items,
/// `1 / n3`, the inverse for each block (deepest block first), and
/// `h n0 n1 n2 n3`, which the script compares with one. `n` is `|yT|^2` for a
/// tangent and `|xT - xQ|^2` for a chord, and a tangent's block inverses carry
/// the slope's factor 3/2.
fn inverse_program(chord: bool) -> (Program, Vec<V>) {
    let count = 3 * BLOCK + 2 + COMB_ITEMS + 2;
    let comb = 3 * BLOCK + 2;
    let (mut program, inputs) = bounded(count, &[comb - 2, comb - 1, comb + 3, comb + 4]);
    let (n3, h) = (inputs[count - 2], inputs[count - 1]);
    let norms: Vec<V> = (0..3)
        .map(|k| {
            let b = &inputs[k * BLOCK..(k + 1) * BLOCK];
            let (d0, d1) = if chord {
                (
                    program.sop(vec![(1, Term::Lin(b[7])), (-1, Term::Lin(b[3]))], false),
                    program.sop(vec![(1, Term::Lin(b[8])), (-1, Term::Lin(b[4]))], false),
                )
            } else {
                (b[9], b[10])
            };
            program.sop_pinned(vec![(1, Term::Mul(d0, d0)), (1, Term::Mul(d1, d1))])
        })
        .collect();
    let n01 = program.sop_pinned(vec![(1, Term::Mul(norms[0], norms[1]))]);
    let n012 = program.sop(vec![(1, Term::Mul(n01, norms[2]))], true);
    let comb_inverse = program.sop_pinned(vec![(1, Term::Mul(h, n012))]);
    let scaled = if chord {
        h
    } else {
        program.sop(vec![(1, Term::MulConst(h, tangent_scale()))], true)
    };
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

/// One public input is split into three rows of 88 bits, and one column of
/// the rows indexes an 8-entry table: 88 rounds, one per walk step.
pub(crate) const ROWS: usize = 3;
pub(crate) const BITS: usize = 88;
const ENTRIES: usize = 1 << ROWS;
/// Main-stack items of the comb data: the packed rows `M`, the table, the mask.
const COMB_DATA: usize = 2 + 2 * ENTRIES;
/// Distance in bits between two rows in `M`.
const SPACING: usize = BITS + 1;

/// First half of a comb round `T <- 2T + E` for the affine accumulator
/// `T = (x, y)` and table entry `E`, computed as `(T + E) + T` with one
/// inversion. Inputs: `x, y, ex, ey`. Outputs: `x, y, ex, n1, d1, d2, D, d1 D`
/// with `n1 = ey - y`, `d1 = ex - x`, `d2 = d1^2` and
/// `D = n1^2 - (2x + ex) d2 = d1^2 (x(T + E) - x)`.
fn comb_first_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(4, &[]);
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
fn comb_second_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(COMB_ITEMS + 1 + 3, &[3, 4]);
    let (x, y, ex, n1, d1, d2, big_d, i) = (
        inputs[0], inputs[1], inputs[2], inputs[3], inputs[4], inputs[5], inputs[6], inputs[7],
    );
    let i1 = program.sop(vec![(1, Term::Mul(i, big_d))], true);
    let i2 = program.sop(vec![(1, Term::Mul(i, d1))], true);
    let l1 = program.sop_pinned(vec![(1, Term::Mul(n1, i1))]);
    let w = program.sop(vec![(1, Term::Mul(y, d2))], true);
    let l2 = program.sop_pinned(vec![(-1, Term::Lin(l1)), (-2, Term::Mul(w, i2))]);
    let x3 = program.sop_pinned(vec![
        (1, Term::Mul(l2, l2)),
        (-1, Term::Mul(l1, l1)),
        (1, Term::Lin(ex)),
    ]);
    let dx = program.sop(vec![(1, Term::Lin(x)), (-1, Term::Lin(x3))], false);
    let y3 = program.sop_pinned(vec![(1, Term::Mul(l2, dx)), (-1, Term::Lin(y))]);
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

/// Replace the top block's `Q` by `psi(Q)`. Inputs: `P+, P-`, one block;
/// outputs: the block, `P+, P-`.
pub(crate) struct PsiProgram {
    pub(crate) program: Program,
    outputs: Vec<V>,
    pub(crate) image: [V; 4],
}

fn psi_program() -> PsiProgram {
    let (mut program, inputs) = bounded(2 + BLOCK, &[0, 1]);
    let b = &inputs[2..];
    let [tx, ty] = psi_terms([(b[3], b[4]), (b[5], b[6])]);
    let x = fp2_sum(&mut program, vec![tx], true);
    let y = fp2_sum(&mut program, vec![ty], true);
    let image = [x.0, x.1, y.0, y.1];
    let mut outputs = b[..3].to_vec();
    outputs.extend(image);
    outputs.extend(&b[7..]);
    outputs.extend([inputs[0], inputs[1]]);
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
    let difference = program.sop(vec![(1, Term::Lin(p_plus)), (-1, Term::Lin(p_minus))], false);
    let sum = program.sop(vec![(1, Term::Lin(p_plus)), (1, Term::Lin(p_minus))], false);
    let next_plus = program.sop(vec![(1, Term::Lin(value)), (1, Term::Lin(z))], false);
    let next_minus = program.sop(vec![(1, Term::Lin(value)), (-1, Term::Lin(z))], false);
    let next_acc = program.sop(
        vec![
            (1, Term::Mul(acc, rho)),
            (1, Term::Mul(difference, value)),
            (-1, Term::Mul(sum, z)),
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
/// The rows of the input select among `IC1, 2^88 IC1, 2^176 IC1`. The comb
/// starts at a fixed point `S` and runs `T <- 2T + table[d]` once per column.
/// Every entry carries `H = (IC0 - 2^88 S) / (2^88 - 1)`, so the 88 rounds end
/// on `vk_x` itself. `S` has no known relation to the bases, which keeps the
/// affine rounds away from their exceptional cases.
fn comb_constants(vk: &VerifyingKey<Bn254>) -> (Vec<[BigUint; 2]>, [BigUint; 2]) {
    let shift = BigUint::one() << BITS;
    let times = |point: G1Affine, scalar: &BigUint| point.mul_bigint(scalar.to_u64_digits());
    let bases: Vec<G1Projective> = (0..ROWS)
        .map(|row| times(vk.gamma_abc_g1[1], &(BigUint::one() << (row * BITS))))
        .collect();
    let start = times(
        G1Affine::generator(),
        &BigUint::from_bytes_le(b"groth16 comb vk_x start point"),
    )
    .into_affine();
    let inverse = (&shift - 1u32).modinv(&r()).unwrap();
    let h = times(
        (vk.gamma_abc_g1[0].into_group() - times(start, &shift)).into_affine(),
        &inverse,
    );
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
    (table, g1(&start))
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
    let mut outputs = inputs.clone();
    outputs.extend([b.0, b.1]);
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
    // H_n = h_n(z^2) for the class h_n + w of c^(p^n).
    let frobenius: Vec<V> = (1..=3u32)
        .map(|n| {
            let sign = if n % 2 == 1 { -1 } else { 1 };
            let mut terms = Vec::new();
            for (k, &(a0, a1)) in tower.iter().enumerate() {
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
                assert!(!re.is_empty());
                let re = program.sop_pinned(re);
                let coordinate = if im.is_empty() {
                    re
                } else {
                    let im = program.sop_pinned(im);
                    program.sop_pinned(vec![(1, Term::Lin(re)), (1, Term::Mul(im, u))])
                };
                terms.push(match k {
                    0 => (1, Term::Lin(coordinate)),
                    _ => (1, Term::Mul(coordinate, powers[k - 1])),
                });
            }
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

    let mut outputs = inputs[18..].to_vec();
    outputs.extend([
        rhs, rho, z, z2, z4, z6, z8, z10, c_plus, c_minus, tail_plus, tail_minus, z3, uz3,
    ]);
    let mut block = |program: &mut Program, x: V, y: V, q: [V; 4], t: [V; 4]| {
        let xz = program.sop_pinned(vec![(1, Term::Mul(x, z))]);
        let uxz = program.sop_pinned(vec![(1, Term::Mul(u, xz))]);
        outputs.extend([xz, uxz, y]);
        outputs.extend(q);
        outputs.extend(t);
    };
    let claimed_y = copy(&mut program, vy);
    for (point, x, y) in [(&key.gamma, vx, claimed_y), (&key.delta, cx, cy)] {
        let q = std::array::from_fn(|i| constant(&mut program, &point[i]));
        let t = std::array::from_fn(|i| constant(&mut program, &point[i]));
        block(&mut program, x, y, q, t);
    }
    let negated = program.sop_pinned(vec![(-1, Term::Lin(ay))]);
    let t = std::array::from_fn(|i| copy(&mut program, b[i]));
    block(&mut program, ax, negated, [b[0], b[1], b[2], b[3]], t);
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
    let b = &inputs[state + C_LEN + 2 * BLOCK..state + C_LEN + 3 * BLOCK];
    let q = [(b[3], b[4]), (b[5], b[6])];
    let (x, y) = ((b[7], b[8]), (b[9], b[10]));
    let total = program.sop_pinned(vec![
        (1, Term::Mul(acc, rho)),
        (1, Term::Lin(p_plus)),
        (-1, Term::Lin(p_minus)),
    ]);
    // Q has become psi^2(B) in the two post steps, so psi(Q) = psi^3(B).
    let [mut tx, mut ty] = psi_terms(q);
    // x - psi(Q).x and y + psi(Q).y
    for terms in [&mut tx.0, &mut tx.1] {
        for term in terms.iter_mut() {
            term.0 = -term.0;
        }
    }
    tx.0.push((1, Term::Lin(x.0)));
    tx.1.push((1, Term::Lin(x.1)));
    ty.0.push((1, Term::Lin(y.0)));
    ty.1.push((1, Term::Lin(y.1)));
    let dx = fp2_sum(&mut program, vec![tx], true);
    let dy = fp2_sum(&mut program, vec![ty], true);
    let cx = program.sop_pinned(vec![(1, Term::Lin(comb_x)), (-1, Term::Lin(inputs[0]))]);
    let cy = program.sop_pinned(vec![(1, Term::Lin(comb_y)), (-1, Term::Lin(inputs[1]))]);
    (program, vec![total, rhs, dx.0, dx.1, dy.0, dy.1, cx, cy])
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
    let close = |ops: &mut Vec<Op>, degree: &mut usize, max_degree: &mut usize| {
        ops.push(Op::GroupEnd);
        *max_degree = (*max_degree).max(*degree + CLASS_DEGREE);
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
    max_degree = max_degree.max(degree + tail);
    ops.extend([Op::PostAdd(1), Op::PostAdd(-1), Op::Tail]);
    Schedule {
        ops,
        groups,
        quotient: (max_degree - 13) / 2 + 1,
    }
}

impl Schedule {
    /// The cheapest schedule. A group costs six 33-byte items and about 22 WU
    /// of execution; a quotient coefficient costs one item and about 3 WU.
    pub(crate) fn new() -> Self {
        let schedule = (100..600)
            .map(schedule_with_limit)
            .min_by_key(|schedule| 220 * schedule.groups + 36 * schedule.quotient)
            .unwrap();
        let steps = schedule
            .ops
            .iter()
            .filter(|op| matches!(op, Op::Double | Op::Add(_) | Op::PostAdd(_)))
            .count();
        assert_eq!(steps, BITS, "one comb round per walk step");
        schedule
    }

    /// Witness items of the hints: one inverse per walk step and six
    /// coefficients per group.
    pub(crate) fn hint_items(&self) -> usize {
        BITS + 6 * self.groups
    }
}

/// Witness items between the quotient and the hints:
/// `gc (6), B (4), A (2), C (2)`, the public input and `vk_x (2)`.
pub(crate) const PROOF_ITEMS: usize = 6 + 4 + 2 + 2 + 1 + 2;

// ---------------------------------------------------------------------------
// Script.

pub(crate) struct Fragments {
    pub(crate) double: PairProgram,
    pub(crate) add: [PairProgram; 2],
    pub(crate) psi: PsiProgram,
}

impl Fragments {
    pub(crate) fn new() -> Self {
        Self {
            double: double_program(),
            add: [add_program(1), add_program(-1)],
            psi: psi_program(),
        }
    }

    pub(crate) fn add(&self, sign: i8) -> &PairProgram {
        &self.add[if sign > 0 { 0 } else { 1 }]
    }
}

fn compiled(program: &(Program, Vec<V>)) -> Vec<u8> {
    program.0.compile_in_place(&program.1)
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
    let number = |out: &mut Vec<u8>, value: usize| push_number(out, &BigUint::from(value));
    number(out, 2);
    out.push(OP_ROLL);
    out.push(OP_DUP);
    push_number(out, &r());
    out.extend([OP_LESSTHAN, OP_VERIFY]);
    // Spread the rows: each pass moves the rows above row `i` up by one bit,
    // k + ((k >> s) << s) with s = i bits + i - 1.
    for row in 1..ROWS {
        let shift = row * BITS + row - 1;
        out.push(OP_DUP);
        number(out, shift);
        out.push(OP_RSHIFT);
        number(out, shift);
        out.extend([OP_LSHIFT, OP_ADD]);
    }
    for entry in key.table.iter().rev() {
        push_number(out, &entry[0]);
        push_number(out, &entry[1]);
    }
    let mask = (0..ROWS).fold(BigUint::zero(), |acc, i| acc + (BigUint::one() << (SPACING * i)));
    push_number(out, &mask);
}

/// Push the table entry of a comb column on top of the accumulator `x, y`,
/// which sits `above` items over the comb data.
///
/// The column's bits of `M` are masked and reduced modulo `2^SPACING - 2`,
/// where `2^SPACING = 2`, which yields the table index `b0 + 2 b1 + 4 b2`.
/// The entry is selected by `OP_PICK` with a computed depth.
fn comb_select(out: &mut Vec<u8>, column: usize, above: usize) {
    let number = |out: &mut Vec<u8>, value: usize| push_number(out, &BigUint::from(value));
    number(out, column);
    number(out, above + 4 + 2 * ENTRIES);
    out.extend([OP_PICK, OP_SWAP, OP_RSHIFT]);
    number(out, above + 3);
    out.extend([OP_PICK, OP_AND]);
    push_number(out, &((BigUint::one() << SPACING) - 2u32));
    out.extend([OP_MOD, OP_2MUL, OP_DUP]);
    number(out, above + 5);
    out.extend([OP_ADD, OP_PICK, OP_SWAP]);
    number(out, above + 4);
    out.extend([OP_ADD, OP_PICK]);
}

/// Roll the deepest block to the top.
fn rotate(out: &mut Vec<u8>) {
    for _ in 0..BLOCK {
        push_number(out, &BigUint::from(3 * BLOCK + 1));
        out.push(OP_ROLL);
    }
}

/// The verifier script for a verifying key with one public input. It leaves
/// one true item.
///
/// Witness, deepest first: the quotient `Q` (highest coefficient first),
/// `gc (6), B (4), A (2), C (2)`, the public input, `vk_x (2)`, then the hints
/// in the order the script uses them: one inverse per walk step and six
/// coefficients per group.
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

    // Transcript: h <- SHA256(h || item) from the top of the stack down; the
    // items move to the altstack. rho is the chain before the quotient, z the
    // chain after it.
    s.part("transcript", |out| {
        let absorb = [OP_SWAP, OP_DUP, OP_TOALTSTACK, OP_CAT, OP_SHA256];
        out.push(OP_0);
        for _ in 0..schedule.hint_items() + PROOF_ITEMS {
            out.extend(absorb);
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
        out.push(OP_FROMALTSTACK);
        for _ in 1..schedule.quotient {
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
        for limb in field::twist_b().iter().rev() {
            push_number(out, limb);
            out.push(OP_EQUALVERIFY);
        }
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
    let comb_first = {
        let (program, outputs) = comb_first_program();
        program.compile(&outputs)
    };
    let comb_second = {
        let (program, outputs) = comb_second_program();
        program.compile(&outputs)
    };
    let inverse = [
        compiled(&inverse_program(false)),
        compiled(&inverse_program(true)),
    ];
    let double = fragments
        .double
        .program
        .compile_in_place(&fragments.double.outputs);
    let add: Vec<Vec<u8>> = fragments
        .add
        .iter()
        .map(|add| add.program.compile_in_place(&add.outputs))
        .collect();
    let psi = fragments.psi.program.compile_in_place(&fragments.psi.outputs);

    // A walk step starts with a comb round and one hinted inverse for the
    // round and the three pairs. The derived inverses wait on the altstack.
    let mut column = BITS;
    let mut step = |s: &mut Builder, chord: bool, label: &'static str, fragment: &[u8]| {
        column -= 1;
        s.part("vk_x comb", |out| {
            out.extend([OP_FROMALTSTACK, OP_FROMALTSTACK]);
            comb_select(out, column, 1 + STATE);
            out.extend(&comb_first);
        });
        s.part("step inverses", |out| {
            out.extend([OP_FROMALTSTACK, OP_FROMALTSTACK, OP_SWAP, OP_TOALTSTACK]);
            out.extend(&inverse[chord as usize]);
            out.extend([OP_1, OP_EQUALVERIFY]);
        });
        s.part("vk_x comb", |out| {
            out.extend(&comb_second);
            out.extend([OP_TOALTSTACK; 5]);
        });
        s.part(label, |out| {
            for _ in 0..3 {
                rotate(out);
                out.push(OP_FROMALTSTACK);
                out.extend(fragment);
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
                s.part("psi", |out| {
                    for _ in 0..3 {
                        rotate(out);
                        out.extend(&psi);
                    }
                });
                step(&mut s, true, "chord steps", &add[if sign > 0 { 0 } else { 1 }]);
            }
            Op::GroupEnd => s.part("group boundaries", |out| {
                out.extend([OP_FROMALTSTACK; 9]);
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
        out.extend([OP_NOT, OP_VERIFY].repeat(6));
        out.push(OP_EQUAL);
    });
    (s.out, s.parts)
}
