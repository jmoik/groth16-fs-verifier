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
//!    in a tangent step also serves one round of the `vk_x` comb. The running product is kept
//!    at `z` and `-z`; at each group boundary it is folded into an
//!    accumulator against the hinted class.
//! 4. Check the batched identity `acc = z P12(z) Q(z^2)`, that `B`'s walk
//!    ends at the x-coordinate of `psi^3(B)` (G2 membership) and that the comb
//!    ends on the claimed `vk_x`.
//!
//! Main stack in the loop, deepest first:
//!   `vk_x (2)`, the comb data (18), `RHS`, `C` (13), `F0, F1, F2`, `T0, T1, T2`, `P+`, `P-`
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
use crate::program::{assemble, fp2_lin, fp2_mul, fp2_mul_conj, fp2_sum, push_index, push_number, Fp2V, Program, Term, Terms, V};

pub(crate) const C_LEN: usize = 13;
pub(crate) const BLOCK: usize = 14;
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

// Names for the listings of the stack regions described above.

/// The pair items: each walk's read-only items, then the current points, the
/// one stepped next first.
fn pair_names() -> String {
    let fixed = ["g", "d", "b"].map(|w| format!("xz_{w} uxz_{w} yp_{w} qx0_{w} qx1_{w} qy0_{w} qy1_{w} k0_{w} k1_{w} yq_{w}"));
    format!("{} x0 x1 y0 y1 x0_2 x1_2 y0_2 y1_2 x0_3 x1_3 y0_3 y1_3", fixed.join(" "))
}

/// `C`, the pair items and the running product.
fn state_names() -> String {
    format!("rho z z2 z4 z6 z8 z10 cp cm tp tm z3 uz3 {} pp pm", pair_names())
}

// ---------------------------------------------------------------------------
// Walk steps.

/// A walk step on the top pair block. Program inputs, deepest first:
/// `z^3, U z^3`, the three walks' read-only items, the three current points,
/// `P+, P-`, (for chord steps `dx0, dx1`), and `inv`.
pub(crate) struct PairProgram {
    pub(crate) program: Program,
    outputs: Vec<V>,
    pub(crate) slope: [V; 2],
    /// Constant term `c0 = l x - y` when computed inside the program (tangent steps).
    pub(crate) c0: Option<[V; 2]>,
    pub(crate) next: [V; 4],
    /// The inputs that hold the walk's base `Q`, optional `dx = xT - xQ`, and `inv`.
    pub(crate) q: [V; 4],
    pub(crate) dx: Option<[V; 2]>,
    pub(crate) inv: V,
}

/// Read-only items of a block: `xP z, U xP z, yP, Q (4), K0, K1, YQ`.
pub(crate) const FIXED: usize = BLOCK - 4;
/// The pair items: the read-only items of the three pairs, then their
/// current points `T` (4 each), the deepest `T` next to be stepped.
pub(crate) const T_REGION: usize = 3 * FIXED;
/// Program inputs for a tangent step: `z^3, U z^3`, the pair items, `P+, P-, inv`.
pub(crate) const PAIR_INPUTS: usize = 2 + 3 * BLOCK + 2 + 1;
/// Index of the stepped walk's current point `T`.
pub(crate) const PAIR_T: usize = 2 + T_REGION;

/// The bound of the running product `P+, P-` where a step program reads it.
/// Its reduction is deferred: pair 0 reads a square (below `4p^2`), a residue
/// product (below `p^2`) or a group's start (below `2p`); pair 1 reads pair 0's
/// reduced product; pair 2 reads pair 1's unreduced product (below `p^2`).
fn product_bound(pair: usize) -> BigUint {
    let p = p();
    match pair {
        0 => &p * &p * 4u32,
        1 => &p - 1u32,
        _ => &p * &p,
    }
}

/// Tangent step `T <- 2T`: slope `3 x^2 / (2 y) = x^2 conj(y) * (3/2) / |y|^2`.
fn double_program(pair: usize) -> PairProgram {
    let p_index = 2 + 3 * BLOCK;
    let p = p();
    let mut bounds = vec![&p - 1u32; PAIR_INPUTS];
    bounds[p_index] = product_bound(pair);
    bounds[p_index + 1] = product_bound(pair);
    for k in 0..3 {
        bounds[2 + k * FIXED + 2] = y_bias() + &p;
    }
    // z^3 is stored plus p, so that odd needs no bias.
    bounds[0] = &p * 2u32;
    let (mut program, inputs) = Program::with_bounds(bounds);
    program.name(&inputs, &format!("z3 uz3 {} pp pm inv", pair_names()));
    for k in 0..3 {
        program.set_floor(inputs[2 + k * FIXED + 2], y_bias() - &p);
    }
    program.set_floor(inputs[0], p.clone());
    let (z3, uz3) = (inputs[0], inputs[1]);
    let (p_plus, p_minus) = (inputs[p_index], inputs[p_index + 1]);
    let b = &inputs[2 + pair * FIXED..2 + (pair + 1) * FIXED];
    let (xz, uxz, y_p) = (b[0], b[1], b[2]);
    let t = [
        (inputs[PAIR_T], inputs[PAIR_T + 1]),
        (inputs[PAIR_T + 2], inputs[PAIR_T + 3]),
    ];
    let inv = inputs[PAIR_INPUTS - 1];
    let [x, y] = t;

    // x^2 = ((x0 + x1)(x0 + p - x1), 2 x0 x1) mod p — saves 1 MUL and 1 64B bias push.
    let x_sum = program.sop(vec![(1, Term::Lin(x.0)), (1, Term::Lin(x.1))], false);
    let x_diff = program.sop(vec![(1, Term::Lin(x.0)), (-1, Term::Lin(x.1))], false);
    let x2 = (
        program.sop_pinned(vec![(1, Term::Mul(x_sum, x_diff))]),
        program.sop_pinned(vec![(2, Term::Mul(x.0, x.1))]),
    );
    let m = fp2_sum(&mut program, vec![fp2_mul_conj(x2, y)], true);
    let slope = (
        program.sop_pinned(vec![(1, Term::Mul(m.0, inv))]),
        program.sop_pinned(vec![(1, Term::Mul(m.1, inv))]),
    );
    let nx = fp2_sum(&mut program, vec![fp2_mul(slope, slope, 1), fp2_lin(x, -2)], true);
    // c0.1 carries a multiple of p large enough that ny needs no bias.
    let (mut re, mut im) = fp2_mul(slope, x, 1);
    re.push((-1, Term::Lin(y.0)));
    im.extend([(1, Term::Const((BigUint::one() << 510) / &p * &p)), (-1, Term::Lin(y.1))]);
    let c0 = fp2_sum(&mut program, vec![(re, im)], false);
    let ny = fp2_sum(&mut program, vec![fp2_lin(c0, 1), fp2_mul(slope, nx, -1)], true);
    // The line at z is yP + odd and at -z is yP - odd.
    let odd = program.sop_pinned(vec![
        (-1, Term::Mul(slope.0, xz)),
        (-1, Term::Mul(slope.1, uxz)),
        (1, Term::Mul(c0.0, z3)),
        (1, Term::Mul(c0.1, uz3)),
    ]);
    let at_z = program.sop(vec![(1, Term::Lin(y_p)), (1, Term::Lin(odd))], true);
    let at_minus_z = program.sop(vec![(1, Term::Lin(y_p)), (-1, Term::Lin(odd))], true);
    // Pair 1 leaves P+, P- unreduced for pair 2 to multiply and reduce once
    // (pair 0 absorbs the unreduced square or residue product the same way).
    let reduce_p = pair != 1;
    let next_plus = program.sop(vec![(1, Term::Mul(p_plus, at_z))], reduce_p);
    let next_minus = program.sop(vec![(1, Term::Mul(p_minus, at_minus_z))], reduce_p);
    program.name(
        &[m.0, m.1, slope.0, slope.1, nx.0, nx.1, c0.0, c0.1, ny.0, ny.1, odd, at_z, at_minus_z, next_plus, next_minus],
        "m0 m1 l0 l1 nx0 nx1 c0 c1 ny0 ny1 odd line line_neg pp_ pm_",
    );

    let mut outputs = inputs[..PAIR_T].to_vec();
    outputs.extend(&inputs[PAIR_T + 4..p_index]);
    outputs.extend([nx.0, nx.1, ny.0, ny.1, next_plus, next_minus]);
    PairProgram {
        program,
        outputs,
        q: [b[3], b[4], b[5], b[6]],
        dx: None,
        inv,
        slope: [slope.0, slope.1],
        c0: Some([c0.0, c0.1]),
        next: [nx.0, nx.1, ny.0, ny.1],
    }
}

/// The multiple of p that each pair's `yP` carries, so that `yP - odd` needs
/// no bias.
fn y_bias() -> BigUint {
    p() * 2u32
}

/// Chord step `T <- T + sign Q`: slope `(yT - sign yQ) conj(dx) / |dx|^2`,
/// where `dx = xT - xQ` and `inv = 1 / |dx|^2` are computed by `inverse_chord`.
/// Because the line also passes through `(xQ, sign yQ)`, its odd part is
/// `l0 K0 + l1 K1 - sign YQ` using the precomputed loop-invariant `(K0, K1, YQ)`.
fn add_program(sign: i64, pair: usize) -> PairProgram {
    let p_index = 2 + 3 * BLOCK;
    let count = PAIR_INPUTS + 2;
    let p = p();
    let mut bounds = vec![&p - 1u32; count];
    bounds[p_index] = product_bound(pair);
    bounds[p_index + 1] = product_bound(pair);
    // dx0, dx1 = xT + (-xQ) < 2p.
    bounds[p_index + 2] = &p * 2u32;
    bounds[p_index + 3] = &p * 2u32;
    for k in 0..3 {
        bounds[2 + k * FIXED + 2] = y_bias() + &p;
    }
    bounds[0] = &p * 2u32;
    let (mut program, inputs) = Program::with_bounds(bounds);
    program.name(&inputs, &format!("z3 uz3 {} pp pm dx0 dx1 inv", pair_names()));
    for k in 0..3 {
        program.set_floor(inputs[2 + k * FIXED + 2], y_bias() - &p);
    }
    program.set_floor(inputs[0], p.clone());
    let (p_plus, p_minus) = (inputs[p_index], inputs[p_index + 1]);
    let b = &inputs[2 + pair * FIXED..2 + (pair + 1) * FIXED];
    let (y_p, qy, k0, k1, yq) = (b[2], (b[5], b[6]), b[7], b[8], b[9]);
    let t = [
        (inputs[PAIR_T], inputs[PAIR_T + 1]),
        (inputs[PAIR_T + 2], inputs[PAIR_T + 3]),
    ];
    let dx = (inputs[p_index + 2], inputs[p_index + 3]);
    let inv = inputs[count - 1];
    let [x, y] = t;

    let dy = fp2_sum(&mut program, vec![fp2_lin(y, 1), fp2_lin(qy, -sign)], false);
    let m = fp2_sum(&mut program, vec![fp2_mul_conj(dy, dx)], true);
    let slope = (
        program.sop_pinned(vec![(1, Term::Mul(m.0, inv))]),
        program.sop_pinned(vec![(1, Term::Mul(m.1, inv))]),
    );
    // nx = l^2 - xT - xQ = l^2 + dx - 2 xT (since dx = xT - xQ).
    let nx0 = program.sop_pinned(vec![
        (1, Term::Mul(slope.0, slope.0)),
        (-1, Term::Mul(slope.1, slope.1)),
        (1, Term::Lin(dx.0)),
        (-2, Term::Lin(x.0)),
    ]);
    let nx1_half = program.sop(vec![(1, Term::Mul(slope.0, slope.1)), (-1, Term::Lin(x.1))], false);
    let nx1 = program.sop_pinned(vec![(2, Term::Lin(nx1_half)), (1, Term::Lin(dx.1))]);
    let nx = (nx0, nx1);
    // ny = l (xT - nx) - yT.
    let tx = (
        program.sop(vec![(1, Term::Lin(x.0)), (-1, Term::Lin(nx.0))], false),
        program.sop(vec![(1, Term::Lin(x.1)), (-1, Term::Lin(nx.1))], false),
    );
    let ny = fp2_sum(&mut program, vec![fp2_mul(slope, tx, 1), fp2_lin(y, -1)], true);
    let odd_lin = program.sop(
        vec![(1, Term::Mul(slope.0, k0)), (1, Term::Mul(slope.1, k1))],
        false,
    );
    let odd = program.sop_pinned(vec![(1, Term::Lin(odd_lin)), (-sign, Term::Lin(yq))]);
    let at_z = program.sop(vec![(1, Term::Lin(y_p)), (1, Term::Lin(odd))], true);
    let at_minus_z = program.sop(vec![(1, Term::Lin(y_p)), (-1, Term::Lin(odd))], true);
    let reduce_p = pair != 1;
    let next_plus = program.sop(vec![(1, Term::Mul(p_plus, at_z))], reduce_p);
    let next_minus = program.sop(vec![(1, Term::Mul(p_minus, at_minus_z))], reduce_p);
    program.name(
        &[dy.0, dy.1, m.0, m.1, slope.0, slope.1, nx.0, nx.1, tx.0, tx.1, ny.0, ny.1, odd, at_z, at_minus_z, next_plus, next_minus],
        "dy0 dy1 m0 m1 l0 l1 nx0 nx1 tx0 tx1 ny0 ny1 odd line line_neg pp_ pm_",
    );

    let mut outputs = inputs[..PAIR_T].to_vec();
    outputs.extend(&inputs[PAIR_T + 4..p_index]);
    outputs.extend([nx.0, nx.1, ny.0, ny.1, next_plus, next_minus]);
    PairProgram {
        program,
        outputs,
        q: [b[3], b[4], b[5], b[6]],
        dx: Some([dx.0, dx.1]),
        inv,
        slope: [slope.0, slope.1],
        c0: None,
        next: [nx.0, nx.1, ny.0, ny.1],
    }
}

/// Main-stack items of a comb round between its two halves:
/// `x, y, ex, n1, d1, d2, D` (see [`comb_first_program`]).
pub(crate) const COMB_ITEMS: usize = 7;

/// The inverses of a step from one hinted inverse: `h = 1 / (n0 n1 n2 n3)` in
/// a tangent step, which has a comb round, and `1 / (n0 n1 n2)` in a chord step.
/// Inputs: the three blocks, `P+, P-`, in a tangent step the comb round's
/// items and its denominator `n3`, and `h`. Outputs: the blocks, `P+, P-`, the
/// comb items, `1 / n3`, the inverse for each block (deepest block first), and
/// `h` times the denominators, which the script compares with one. `n` is
/// `|yT|^2` for a tangent and `|xT - xQ|^2` for a chord, and a tangent's block
/// inverses carry the slope's factor 3/2.
pub(crate) fn inverse_program(chord: bool) -> (Program, Vec<V>) {
    let comb = !chord;
    let base = 3 * BLOCK + 2;
    let count = base + if comb { COMB_ITEMS + 2 } else { 1 };
    let p = p();
    let mut bounds = vec![&p - 1u32; count];
    // P+, P- pass through as pair 0 will read them.
    bounds[base - 2] = product_bound(0);
    bounds[base - 1] = product_bound(0);
    if comb {
        bounds[base + 3] = &p * 2u32;
        bounds[base + 4] = &p * 2u32;
    }
    let (mut program, inputs) = Program::with_bounds(bounds);
    let comb_names = if comb { "cx cy ex n1 d1 d2 dd n3" } else { "" };
    program.name(&inputs, &format!("{} pp pm {comb_names} h", pair_names()));
    let h = inputs[count - 1];
    let mut dxs: Vec<[V; 2]> = Vec::new();
    let norms: Vec<V> = (0..3)
        .map(|k| {
            let (q, t) = (&inputs[k * FIXED..], &inputs[T_REGION + 4 * k..]);
            let (d0, d1) = if chord {
                let d0 = program.sop(vec![(1, Term::Lin(t[0])), (1, Term::Lin(q[3]))], false);
                let d1 = program.sop(vec![(1, Term::Lin(t[1])), (1, Term::Lin(q[4]))], false);
                dxs.push([d0, d1]);
                (d0, d1)
            } else {
                (t[2], t[3])
            };
            program.sop_pinned(vec![(1, Term::Mul(d0, d0)), (1, Term::Mul(d1, d1))])
        })
        .collect();
    let n01 = program.sop_pinned(vec![(1, Term::Mul(norms[0], norms[1]))]);
    if chord {
        // h = 1 / (n0 n1 n2); check = h n0 n1 n2. Also forward each pair's dx = xT - xQ.
        let t = program.sop_pinned(vec![(1, Term::Mul(h, norms[2]))]);
        let i0 = program.sop_pinned(vec![(1, Term::Mul(t, norms[1]))]);
        let i1 = program.sop_pinned(vec![(1, Term::Mul(t, norms[0]))]);
        let i2 = program.sop_pinned(vec![(1, Term::Mul(h, n01))]);
        let check = program.sop_pinned(vec![(1, Term::Mul(t, n01))]);
        program.name(
            &[dxs[0][0], dxs[0][1], dxs[1][0], dxs[1][1], dxs[2][0], dxs[2][1], i0, i1, i2, check],
            "dx0_0 dx1_0 dx0_1 dx1_1 dx0_2 dx1_2 inv0 inv1 inv2 check",
        );
        let mut outputs = inputs[..count - 1].to_vec();
        outputs.extend([
            dxs[0][0], dxs[0][1], i0,
            dxs[1][0], dxs[1][1], i1,
            dxs[2][0], dxs[2][1], i2,
            check,
        ]);
        return (program, outputs);
    }
    let n3 = inputs[count - 2];
    let n012 = program.sop(vec![(1, Term::Mul(n01, norms[2]))], true);
    // h = 1 / (2 n0 n1 n2 n3), so (2 h) n012 = 1 / n3 and (3 h) n3 = (3/2) / (n0 n1 n2).
    // Scaling h before multiplying keeps 2h and 3h at 32 bytes instead of 96/64 bytes.
    let h2 = program.sop(vec![(2, Term::Lin(h))], false);
    let h3 = program.sop(vec![(1, Term::Lin(h2)), (1, Term::Lin(h))], false);
    let comb_inverse = program.sop_pinned(vec![(1, Term::Mul(h2, n012))]);
    let u = program.sop_pinned(vec![(1, Term::Mul(h3, n3))]);
    let t = program.sop_pinned(vec![(1, Term::Mul(u, norms[2]))]);
    let i0 = program.sop_pinned(vec![(1, Term::Mul(t, norms[1]))]);
    let i1 = program.sop_pinned(vec![(1, Term::Mul(t, norms[0]))]);
    let i2 = program.sop_pinned(vec![(1, Term::Mul(u, n01))]);
    let check = program.sop_pinned(vec![(1, Term::Mul(comb_inverse, n3))]);
    program.name(&[comb_inverse, i0, i1, i2, check], "inv3 inv0 inv1 inv2 check");
    let mut outputs = inputs[..count - 2].to_vec();
    outputs.extend([comb_inverse, i0, i1, i2, check]);
    (program, outputs)
}

// ---------------------------------------------------------------------------
// The vk_x comb.

/// One public input is split into four rows of 64 bits, and one column of
/// the rows indexes a 16-entry table: 64 rounds, one in each tangent step.
pub(crate) const ROWS: usize = 4;
pub(crate) const BITS: usize = 64;
/// Stored table entries: the other half are their negatives.
const ENTRIES: usize = 1 << (ROWS - 1);
/// Main-stack items of the comb data: the table, `3p`, and the top-bit mask (`M` lives on the altstack).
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
    program.name(&inputs, "cx cy ex ey");
    program.set_floor(inputs[2], p.clone());
    program.set_floor(inputs[3], p);
    let (x, y, ex, ey) = (inputs[0], inputs[1], inputs[2], inputs[3]);
    let n1 = program.sop(vec![(1, Term::Lin(ey)), (-1, Term::Lin(y))], false);
    let d1 = program.sop(vec![(1, Term::Lin(ex)), (-1, Term::Lin(x))], false);
    let d2 = program.sop_pinned(vec![(1, Term::Mul(d1, d1))]);
    let s = program.sop(vec![(2, Term::Lin(x)), (1, Term::Lin(ex))], false);
    let big_d = program.sop_pinned(vec![(1, Term::Mul(n1, n1)), (-1, Term::Mul(s, d2))]);
    let product = program.sop_pinned(vec![(1, Term::Mul(d1, big_d))]);
    program.name(&[n1, d1, d2, big_d, product], "n1 d1 d2 dd n3");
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
    program.name(&inputs, "cx cy ex n1 d1 d2 dd inv3 inv0 inv1 inv2");
    let (x, y, ex, n1, d1, d2, big_d, i) = (
        inputs[0], inputs[1], inputs[2], inputs[3], inputs[4], inputs[5], inputs[6], inputs[7],
    );
    let i1 = program.sop(vec![(1, Term::Mul(i, big_d))], true);
    let i2 = program.sop(vec![(1, Term::Mul(i, d1))], true);
    let l1 = program.sop_pinned(vec![(1, Term::Mul(n1, i1))]);
    let y2 = program.sop(vec![(2, Term::Lin(y))], false);
    let w = program.sop(vec![(1, Term::Mul(y2, d2))], true);
    // k = -(l1 + l2), so x3 = l2^2 - l1^2 + ex = k (2 l1 + k) + ex and
    // y3 = l2 (x - x3) - y = (l1 + k)(x3 - x) + (p - y).
    let k = program.sop_pinned(vec![(1, Term::Mul(w, i2))]);
    let s = program.sop(vec![(2, Term::Lin(l1)), (1, Term::Lin(k))], false);
    let x3 = program.sop_pinned(vec![(1, Term::Mul(k, s)), (1, Term::Lin(ex))]);
    let a = program.sop(vec![(1, Term::Lin(l1)), (1, Term::Lin(k))], false);
    let dx = program.sop(vec![(1, Term::Lin(x3)), (-1, Term::Lin(x))], false);
    let neg_y = program.sop(vec![(1, Term::Const(p())), (-1, Term::Lin(y))], false);
    let y3 = program.sop_pinned(vec![(1, Term::Mul(a, dx)), (1, Term::Lin(neg_y))]);
    program.name(&[x3, y3], "cx_ cy_");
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

/// Replace one point `Q` on top of the stack by `psi(Q)`. Inputs and outputs:
/// `qx0, qx1, qy0, qy1`.
pub(crate) struct PsiProgram {
    pub(crate) program: Program,
    pub(crate) image: [V; 4],
}

fn psi_program() -> PsiProgram {
    let (mut program, inputs) = bounded(4, &[]);
    program.name(&inputs, "qx0 qx1 qy0 qy1");
    let [tx, ty] = psi_terms([(inputs[0], inputs[1]), (inputs[2], inputs[3])]);
    let x = fp2_sum(&mut program, vec![tx], true);
    let y = fp2_sum(&mut program, vec![ty], true);
    let image = [x.0, x.1, y.0, y.1];
    program.name(&image, "qx0_ qx1_ qy0_ qy1_");
    PsiProgram { program, image }
}

/// `P+ <- P+^2, P- <- P-^2` (unreduced; the immediately following `double0` reduces).
fn square_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(2, &[0, 1]);
    program.name(&inputs, "pp pm");
    let a = program.sop(vec![(1, Term::Mul(inputs[0], inputs[0]))], false);
    let b = program.sop(vec![(1, Term::Mul(inputs[1], inputs[1]))], false);
    program.name(&[a, b], "pp_ pm_");
    (program, vec![a, b])
}

/// Multiply the running product by two of `Cp, Cm, TP, TM`: `picks` are the
/// offsets from `Cp` of the factors for `P+` and `P-`.
fn factor_program(picks: [usize; 2], reduce: bool) -> (Program, Vec<V>) {
    let count = 6 + 3 * BLOCK + 2;
    let (mut program, inputs) = bounded(count, &[count - 2, count - 1]);
    program.name(&inputs, &format!("cp cm tp tm z3 uz3 {} pp pm", pair_names()));
    let a = program.sop(vec![(1, Term::Mul(inputs[count - 2], inputs[picks[0]]))], reduce);
    let b = program.sop(vec![(1, Term::Mul(inputs[count - 1], inputs[picks[1]]))], reduce);
    program.name(&[a, b], "pp_ pm_");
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
    program.name(&inputs, &format!("{} cx cy acc g0 g1 g2 g3 g4 g5", state_names()));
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
    program.name(&[next_plus, next_minus, next_acc], "pp_ pm_ acc_");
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

/// On-curve residues for `B` on the twist `y^2 = x^3 + 3 / xi`.
/// Inputs: `B (4)`; outputs: `B (4)`, `(yB^2 - xB^3) xi` (two limbs, must be `3, 0`).
fn curve_b_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(4, &[]);
    program.name(&inputs, "bx0 bx1 by0 by1");
    let (bx, by) = ((inputs[0], inputs[1]), (inputs[2], inputs[3]));
    let bx2 = fp2_sum(&mut program, vec![fp2_mul(bx, bx, 1)], true);
    let b = fp2_sum(&mut program, vec![fp2_mul(by, by, 1), fp2_mul(bx2, bx, -1)], true);
    // (y^2 - x^3) xi, which is 3 on the twist y^2 = x^3 + 3 / xi.
    let re = program.sop(vec![(9, Term::Lin(b.0)), (-1, Term::Lin(b.1))], true);
    let im = program.sop(vec![(1, Term::Lin(b.0)), (9, Term::Lin(b.1))], true);
    let mut outputs = inputs.clone();
    outputs.extend([re, im]);
    program.name(&[re, im], "on_b0 on_b1");
    (program, outputs)
}

/// Emit `y^2 - x^3 == 3 mod p` on top two stack items `[x, y]`, leaving `[x, y]`.
fn curve_g1(out: &mut Vec<u8>) {
    let p = p();
    let top510 = (BigUint::one() << 510) / &p * &p;
    // [x, y] -> [x, y, x^2 mod p] -> [x, y, x^3] -> [x, y, y^2 + top510 - x^3 mod p] == 3
    out.extend([OP_OVER, OP_DUP, OP_MUL]);
    push_number(out, &p);
    out.push(OP_MOD);
    push_index(out, 2);
    out.extend([OP_PICK, OP_MUL, OP_OVER, OP_DUP, OP_MUL]);
    push_number(out, &top510);
    out.extend([OP_ADD, OP_SWAP, OP_SUB]);
    push_number(out, &p);
    out.extend([OP_MOD, OP_3, OP_EQUALVERIFY]);
}

fn copy(program: &mut Program, value: V) -> V {
    program.sop(vec![(1, Term::Lin(value))], false)
}

/// Powers of `z` used by Horner evaluation of `Q` and by `setup`.
/// Inputs: `z`. Outputs: `z, z^2, z^4, z^6, z^8, z^10, z^12`.
fn powers_z_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(1, &[]);
    program.name(&inputs, "z");
    let z = inputs[0];
    let z2 = program.sop_pinned(vec![(1, Term::Mul(z, z))]);
    let z4 = program.sop_pinned(vec![(1, Term::Mul(z2, z2))]);
    let z6 = program.sop_pinned(vec![(1, Term::Mul(z2, z4))]);
    let z8 = program.sop_pinned(vec![(1, Term::Mul(z4, z4))]);
    let z10 = program.sop_pinned(vec![(1, Term::Mul(z4, z6))]);
    let z12 = program.sop_pinned(vec![(1, Term::Mul(z6, z6))]);
    program.name(&[z2, z4, z6, z8, z10, z12], "z2 z4 z6 z8 z10 z12");
    (program, vec![z, z2, z4, z6, z8, z10, z12])
}

/// Six-coefficient Horner step for `Q(z^2)` with one reduction modulo `p`.
/// Inputs: `z^2, z^4, z^6, z^8, z^10, z^12, acc, c5, c4, c3, c2, c1, c0`.
fn horner6_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(13, &[]);
    program.name(&inputs, "z2 z4 z6 z8 z10 z12 acc c5 c4 c3 c2 c1 c0");
    let (z2, z4, z6, z8, z10, z12, acc) = (
        inputs[0], inputs[1], inputs[2], inputs[3], inputs[4], inputs[5], inputs[6],
    );
    let c = &inputs[7..13];
    let next = program.sop_pinned(vec![
        (1, Term::Mul(acc, z12)),
        (1, Term::Mul(c[0], z10)),
        (1, Term::Mul(c[1], z8)),
        (1, Term::Mul(c[2], z6)),
        (1, Term::Mul(c[3], z4)),
        (1, Term::Mul(c[4], z2)),
        (1, Term::Lin(c[5])),
    ]);
    program.name(&[next], "acc_");
    (program, vec![z2, z4, z6, z8, z10, z12, next])
}

/// First phase of setup: `RHS = z (u^2 + 1) Q(z^2)`, `Cp/Cm`, `z^3 + p`, `U z^3`,
/// and the tower coordinates of `gc`. Inputs: `z, z^2, z^4, z^6, z^8, z^10,
/// Q(z^2), rho, gc (6), B (4), A (2), C (2), vx, vy`.
fn setup_front_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(24, &[]);
    program.name(&inputs, "z z2 z4 z6 z8 z10 qz rho gc0 gc1 gc2 gc3 gc4 gc5 bx0 bx1 by0 by1 ax ay cx cy vx vy");
    let (z, z2, z4, z6, z8, z10, quotient, rho) = (
        inputs[0], inputs[1], inputs[2], inputs[3], inputs[4], inputs[5], inputs[6], inputs[7],
    );
    let powers = [z2, z4, z6, z8, z10];
    let gc = &inputs[8..14];

    let z3 = program.sop_pinned(vec![(1, Term::Mul(z, z2))]);
    let u = program.sop_pinned(vec![(1, Term::Lin(z6)), (-1, Term::Const(BigUint::from(9u32)))]);
    let uz3 = program.sop_pinned(vec![(1, Term::Mul(u, z3))]);
    // P12(z) = (z^6 - 9)^2 + 1 = u^2 + 1; RHS = z P12(z) Q(z^2).
    let modulus_at_z = program.sop_pinned(vec![(1, Term::Mul(u, u)), (1, Term::Const(BigUint::one()))]);
    let scaled = program.sop_pinned(vec![(1, Term::Mul(z, modulus_at_z))]);
    let rhs = program.sop_pinned(vec![(1, Term::Mul(scaled, quotient))]);

    let mut terms = vec![(1, Term::Lin(gc[0]))];
    for k in 1..6 {
        terms.push((1, Term::Mul(gc[k], powers[k - 1])));
    }
    let gc_value = program.sop_pinned(terms);
    let c_plus = program.sop_pinned(vec![(1, Term::Lin(gc_value)), (1, Term::Lin(z))]);
    let c_minus = program.sop_pinned(vec![(1, Term::Lin(gc_value)), (-1, Term::Lin(z))]);
    let z3_biased = program.sop(vec![(1, Term::Lin(z3)), (1, Term::Const(p()))], false);

    // Reduced tower coordinates a_k = (gc_k + 9 gc_{k+3}) + gc_{k+3} u.
    let mut tower = Vec::with_capacity(6);
    for k in 0..3 {
        tower.push(program.sop_pinned(vec![(1, Term::Lin(gc[k])), (9, Term::Lin(gc[k + 3]))]));
        tower.push(gc[k + 3]);
    }
    let mut outputs = vec![rhs, rho, z, z2, z4, z6, z8, z10, c_plus, c_minus, z3_biased, uz3];
    // Order points as [vx, vy, cx, cy, B(4), ax, ay] so blocks build top-down (B, delta, gamma).
    outputs.extend([
        inputs[22], inputs[23], inputs[20], inputs[21],
        inputs[14], inputs[15], inputs[16], inputs[17], inputs[18], inputs[19],
    ]);
    outputs.extend([copy(&mut program, z2), copy(&mut program, z4), u]);
    outputs.extend(tower);
    program.name(
        &outputs[..12],
        "rhs rho z z2 z4 z6 z8 z10 cp cm z3 uz3",
    );
    (program, outputs)
}

/// `conj(a) * c = (a0 c0 + a1 c1) + (a0 c1 - a1 c0) u` modulo `p`.
/// Shared by `frob1` (9 calls) and `psi` (12 calls).
/// Inputs: `a0, a1, c0, c1`. Outputs: `re, im`.
fn fp2_conj_mul_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(4, &[]);
    program.name(&inputs, "a0 a1 c0 c1");
    let (a0, a1, c0, c1) = (inputs[0], inputs[1], inputs[2], inputs[3]);
    let re = program.sop_pinned(vec![(1, Term::Mul(a0, c0)), (1, Term::Mul(a1, c1))]);
    let im = program.sop_pinned(vec![(1, Term::Mul(a0, c1)), (-1, Term::Mul(a1, c0))]);
    program.name(&[re, im], "re im");
    (program, vec![re, im])
}

/// Evaluate tower coordinates `b0, b1, b2` at `(z^2, z^4, u)` and tuck `h` below them.
/// Inputs: `z2, z4, u, b00, b01, b10, b11, b20, b21`.
/// Outputs: `h, z2, z4, u, b00, b01, b10, b11, b20, b21`.
fn eval_tower_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(9, &[]);
    program.name(&inputs, "z2 z4 u b00 b01 b10 b11 b20 b21");
    let (z2, z4, u) = (inputs[0], inputs[1], inputs[2]);
    let powers = [z2, z4];
    let terms = (0..3)
        .map(|k| {
            let (re, im) = (inputs[3 + 2 * k], inputs[3 + 2 * k + 1]);
            let coord = program.sop_pinned(vec![(1, Term::Lin(re)), (1, Term::Mul(im, u))]);
            match k {
                0 => (1, Term::Lin(coord)),
                _ => (1, Term::Mul(coord, powers[k - 1])),
            }
        })
        .collect();
    let h = program.sop_pinned(terms);
    program.name(&[h], "h");
    let mut outputs = vec![h];
    outputs.extend(&inputs);
    (program, outputs)
}

/// Evaluate `alpha_beta(z^2)` on top of the setup stack.
fn eval_ab_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(28, &[7]);
    program.name(
        &inputs,
        "z2 z4 z6 z8 z10 cp cm z3 uz3 vx vy cx cy bx0 bx1 by0 by1 ax ay h1 h2 h3 ab0 ab1 ab2 ab3 ab4 ab5",
    );
    let powers = &inputs[0..5];
    let ab = &inputs[22..28];
    let mut terms = vec![(1, Term::Lin(ab[0]))];
    for k in 1..6 {
        terms.push((1, Term::Mul(powers[k - 1], ab[k])));
    }
    let fixed = program.sop_pinned(terms);
    program.name(&[fixed], "fixed");
    let mut outputs = inputs[..22].to_vec();
    outputs.push(fixed);
    (program, outputs)
}

/// One half of the tail factor: `(fixed + s)(h1 - s)(h2 + s)(h3 - s) mod p`.
/// Called with `s = z` for `TP` and `s = p - z` for `TM`.
fn tail_half_program() -> (Program, Vec<V>) {
    let p = p();
    let (mut program, inputs) = Program::with_bounds(vec![&p - 1u32, &p - 1u32, &p - 1u32, &p - 1u32, p]);
    program.name(&inputs, "h1 h2 h3 fixed s");
    let (h1, h2, h3, fixed, s) = (inputs[0], inputs[1], inputs[2], inputs[3], inputs[4]);
    let f0 = program.sop_pinned(vec![(1, Term::Lin(fixed)), (1, Term::Lin(s))]);
    let f1 = program.sop(vec![(1, Term::Lin(h1)), (-1, Term::Lin(s))], false);
    let a1 = program.sop_pinned(vec![(1, Term::Mul(f0, f1))]);
    let f2 = program.sop(vec![(1, Term::Lin(h2)), (1, Term::Lin(s))], false);
    let a2 = program.sop_pinned(vec![(1, Term::Mul(a1, f2))]);
    let f3 = program.sop(vec![(1, Term::Lin(h3)), (-1, Term::Lin(s))], false);
    let out = program.sop_pinned(vec![(1, Term::Mul(a2, f3))]);
    program.name(&[out], "val");
    (program, vec![h1, h2, h3, fixed, out])
}

/// Append a block's chord-line invariants `(K0, K1, YQ)` given the block and `(z3, uz3)`:
///   `K0 = (xQ0 z^3 + xQ1 U z^3 - xP z) mod p = (-qx0 z^3 - qx1 U z^3 - xz) mod p`
///   `K1 = (xQ0 U z^3 - xQ1 z^3 - U xP z) mod p = (-qx0 U z^3 + qx1 z^3 - uxz) mod p`
///   `YQ = (qy0 z^3 + qy1 U z^3) mod p`.
/// Inputs: `xz uxz yp qx0 qx1 qy0 qy1 z3 uz3` (`z3` biased `< 2p`).
/// Outputs: `xz uxz yp qx0 qx1 qy0 qy1 k0 k1 yq`.
fn block_k_program() -> (Program, Vec<V>) {
    let (mut program, inputs) = bounded(9, &[7]);
    program.name(&inputs, "xz uxz yp qx0 qx1 qy0 qy1 z3 uz3");
    let (xz, uxz, qx0, qx1, qy0, qy1, z3, uz3) = (
        inputs[0], inputs[1], inputs[3], inputs[4], inputs[5], inputs[6], inputs[7], inputs[8],
    );
    let k0 = program.sop_pinned(vec![
        (-1, Term::Mul(qx0, z3)),
        (-1, Term::Mul(qx1, uz3)),
        (-1, Term::Lin(xz)),
    ]);
    let k1 = program.sop_pinned(vec![
        (1, Term::Mul(qx1, z3)),
        (-1, Term::Mul(qx0, uz3)),
        (-1, Term::Lin(uxz)),
    ]);
    let yq = program.sop_pinned(vec![
        (1, Term::Mul(qy0, z3)),
        (1, Term::Mul(qy1, uz3)),
    ]);
    program.name(&[k0, k1, yq], "k0 k1 yq");
    let mut outputs = inputs[..7].to_vec();
    outputs.extend([k0, k1, yq]);
    (program, outputs)
}

/// Items under the final checks: `vk_x`, the comb data, `RHS`, the state, the
/// comb accumulator, `acc`.
const FINAL_INPUTS: usize = 2 + COMB_DATA + 1 + STATE + 3;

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
        assert_eq!(tangents, BITS, "one comb round per tangent step");
        schedule
    }

    /// Number of step inverses in each segment separated by `Op::GroupEnd` (all 2 or 3).
    pub(crate) fn segment_lengths(&self) -> Vec<usize> {
        let mut lengths = Vec::new();
        let mut count = 0;
        for op in &self.ops {
            match op {
                Op::Double | Op::Add(_) | Op::PostAdd(_) => count += 1,
                Op::GroupEnd => {
                    lengths.push(count);
                    count = 0;
                }
                _ => {}
            }
        }
        lengths.push(count);
        lengths
    }

    /// Whether each witness item above the quotient, deepest first, enters the
    /// transcript. The claimed vk_x and the step-inverse chunks (one per
    /// segment) are left out: the comb and the checks against the denominators
    /// fix them modulo p from the hashed items. That needs every item to play
    /// only the role its position gives it, so the script reads a fixed number
    /// of limbs from each, never as many as the item's size allows.
    pub(crate) fn hashed(&self) -> Vec<bool> {
        let mut out = vec![true; PROOF_ITEMS - 2];
        out.extend([false, false]);
        for _ in 0..self.groups {
            out.extend([false, true]);
        }
        out.push(false);
        out
    }
}

/// Packed witness items between the quotient and the hints:
/// `gc (1 item of 6)`, `B+A (1 item of 6)`, `C (1 item of 2)`, the public input,
/// and `vk_x (2)`.
pub(crate) const PROOF_ITEMS: usize = 1 + 1 + 1 + 1 + 2;

/// Number of packed witness items holding the quotient `Q`: one 2-limb top chunk
/// and `quotient / 6` 6-limb chunks.
pub(crate) fn quotient_chunks(quotient: usize) -> usize {
    assert_eq!(quotient % 6, 2, "quotient length must be 2 mod 6");
    1 + quotient / 6
}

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

/// The stack code of a program, from `schedules/<name>.asm`.
pub(crate) fn scheduled(name: &str) -> Vec<u8> {
    let (_, asm) = SCHEDULES.iter().find(|s| s.0 == name).unwrap_or_else(|| panic!("no schedule {name}"));
    assemble(asm)
}

macro_rules! schedules {
    ($($name:literal),* $(,)?) => {
        &[$(($name, include_str!(concat!("../schedules/", $name, ".asm")))),*]
    };
}

/// The stack code `tools/schedule.py` found for each program with `gsr
/// schedule`. The test `schedules_are_current` verifies it.
const SCHEDULES: &[(&str, &str)] = schedules!(
    "powers_z", "horner6", "curve_b", "setup_front", "fp2_conj_mul", "eval_tower", "eval_ab", "tail_half",
    "block_k", "square", "residue_plus", "residue_minus", "tail", "group_end", "comb_first",
    "comb_second", "inverse_tangent", "inverse_chord", "double0", "double1", "double2",
    "add_plus0", "add_plus1", "add_plus2", "add_minus0", "add_minus1", "add_minus2",
);

/// Every program of the script by the name of its schedule, with its listing:
/// what `gsr schedule` reads and `schedules/<name>.txt` holds.
pub fn listings() -> Vec<(String, String)> {
    let schedule = Schedule::new();
    let count = |op: Op| schedule.ops.iter().filter(|o| **o == op).count();
    let doubles = count(Op::Double);
    let adds = |sign: i8| count(Op::Add(sign)) + count(Op::PostAdd(sign));
    let mut all: Vec<(String, (Program, Vec<V>), usize)> = vec![
        ("powers_z".into(), powers_z_program(), 1),
        ("horner6".into(), horner6_program(), schedule.quotient / 6),
        ("curve_b".into(), curve_b_program(), 1),
        ("setup_front".into(), setup_front_program(), 1),
        ("fp2_conj_mul".into(), fp2_conj_mul_program(), 21),
        ("eval_tower".into(), eval_tower_program(), 3),
        ("eval_ab".into(), eval_ab_program(), 1),
        ("tail_half".into(), tail_half_program(), 2),
        ("block_k".into(), block_k_program(), 9),
        ("square".into(), square_program(), count(Op::Square)),
        ("residue_plus".into(), factor_program([1, 0], false), count(Op::Residue(1))),
        ("residue_minus".into(), factor_program([0, 1], false), count(Op::Residue(-1))),
        ("tail".into(), factor_program([2, 3], true), 1),
        ("group_end".into(), group_end_program(), schedule.groups),
        ("comb_first".into(), comb_first_program(), BITS),
        ("comb_second".into(), comb_second_program(), BITS),
        ("inverse_tangent".into(), inverse_program(false), doubles),
        ("inverse_chord".into(), inverse_program(true), adds(1) + adds(-1)),
    ];
    let Fragments { double, add: [plus, minus], .. } = Fragments::new();
    let pairs = [("double", double, doubles), ("add_plus", plus, adds(1)), ("add_minus", minus, adds(-1))];
    for (name, programs, runs) in pairs {
        for (k, pair) in programs.into_iter().enumerate() {
            all.push((format!("{name}{k}"), (pair.program, pair.outputs), runs));
        }
    }
    all.into_iter()
        .map(|(name, (program, outputs), runs)| {
            let text = format!("# {name}, run {runs} times\n{}", program.listing(&outputs));
            (name, text)
        })
        .collect()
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
    // Precompute 3p once on the stack for negating comb entries (y + p -> 3p - (y + p) = 2p - y).
    push_number(out, &p());
    out.extend([OP_3, OP_MUL]);
    // Top-bit mask at bit BITS + i * SPACING = ((2^65 + 1)(2^130 + 1)) << 64 (14 B vs 34 B push).
    out.push(OP_1);
    push_index(out, SPACING);
    out.extend([OP_LSHIFT, OP_1, OP_ADD, OP_DUP]);
    push_index(out, 2 * SPACING);
    out.extend([OP_LSHIFT, OP_ADD]);
    push_index(out, BITS);
    out.push(OP_LSHIFT);
    // Bring M to the top so the caller can move it to the altstack.
    push_index(out, 2 + 2 * ENTRIES);
    out.push(OP_ROLL);
}

/// Push the table entry of a comb column on top of the accumulator `x, y`,
/// consuming `M` on top of `x, y` and saving `2M` to the altstack.
///
/// The top-bit column of `M` is masked, shifted right by `BITS - 1`, and
/// reduced modulo `2^SPACING - 2`, yielding twice the table index `Σ 2^i b_i`.
/// Because `M` shifts left by 1 each round, every comb round is identical.
fn comb_select(out: &mut Vec<u8>, above: usize) {
    out.extend([OP_DUP, OP_2MUL, OP_TOALTSTACK]);
    push_index(out, above + 3);
    out.extend([OP_PICK, OP_AND]);
    push_index(out, BITS - 1);
    out.push(OP_RSHIFT);
    push_number(out, &((BigUint::one() << SPACING) - 2u32));
    out.push(OP_MOD);
    // Index d >= ENTRIES selects the negative of entry 2 ENTRIES - 1 - d.
    out.push(OP_DUP);
    push_index(out, 2 * ENTRIES);
    out.extend([OP_GREATERTHANOREQUAL, OP_IF]);
    push_index(out, 2 * (2 * ENTRIES - 1));
    out.extend([OP_SWAP, OP_SUB]);
    push_index(out, above + 6);
    out.extend([OP_ADD, OP_DUP, OP_PICK, OP_SWAP, OP_1SUB, OP_PICK]);
    push_index(out, above + 5);
    out.extend([OP_PICK, OP_SWAP, OP_SUB, OP_ELSE]);
    push_index(out, above + 6);
    out.extend([OP_ADD, OP_DUP, OP_PICK, OP_SWAP, OP_1SUB, OP_PICK, OP_ENDIF]);
}

/// The verifier script for a verifying key with one public input. It leaves
/// one true item.
///
/// Witness, deepest first: the quotient `Q` (highest coefficient first, a
/// chunk of two 32-byte limbs and then chunks of six), `gc` (six limbs), `B`
/// and `A` (six), `C` (two), the public input, `vk_x (2)`, then for each segment
/// of the loop one item with its step inverses (two or three limbs, as the
/// schedule fixes), with the group's class (six limbs) between segments.
pub fn verifier_script(vk: &VerifyingKey<Bn254>) -> Vec<u8> {
    labelled_script(vk).0
}

/// Split a packed 2-limb (64-byte) item into two 32-byte limbs.
fn unpack2(out: &mut Vec<u8>) {
    out.push(OP_DUP);
    push_index(out, 32);
    out.extend([OP_LEFT, OP_SWAP]);
    push_index(out, 32);
    out.push(OP_RIGHT);
}

/// Split a packed 3-limb (96-byte) item into three 32-byte limbs.
fn unpack3(out: &mut Vec<u8>) {
    out.push(OP_DUP);
    push_index(out, 32);
    out.extend([OP_LEFT, OP_SWAP]);
    push_index(out, 64);
    out.push(OP_RIGHT);
    unpack2(out);
}

/// Split a packed 6-limb (192-byte) item into six 32-byte limbs via binary split.
fn unpack6(out: &mut Vec<u8>) {
    out.push(OP_DUP);
    push_index(out, 96);
    out.extend([OP_LEFT, OP_SWAP]);
    push_index(out, 96);
    out.extend([OP_RIGHT, OP_TOALTSTACK]);
    unpack3(out);
    out.push(OP_FROMALTSTACK);
    unpack3(out);
}

/// [`verifier_script`] with its parts labelled.
pub fn labelled_script(vk: &VerifyingKey<Bn254>) -> (Vec<u8>, Vec<Part>) {
    let key = Key::new(vk);
    let schedule = Schedule::new();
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
        for _ in 0..quotient_chunks(schedule.quotient) {
            out.extend(absorb);
        }
    });
    // z, z^2..z^10, then Q(z^2) by 6-coeff Horner from packed chunks, then rho.
    s.part("challenges", |out| {
        push_number(out, &p);
        out.push(OP_MOD);
        out.extend(scheduled("powers_z"));
        // Top 2 coefficients of Q: acc = q_{top} z^2 + q_{top-1} mod p.
        out.push(OP_FROMALTSTACK);
        unpack2(out);
        out.push(OP_SWAP);
        push_index(out, 7);
        out.extend([OP_PICK, OP_MUL, OP_ADD]);
        push_number(out, &p);
        out.push(OP_MOD);
        let horner6 = scheduled("horner6");
        for _ in 0..schedule.quotient / 6 {
            out.push(OP_FROMALTSTACK);
            unpack6(out);
            out.extend(&horner6);
        }
        // Drop z^12 under Q(z^2).
        out.push(OP_NIP);
        out.push(OP_FROMALTSTACK);
        push_number(out, &p);
        out.push(OP_MOD);
        // Unpack gc (6), B+A (6), C (2), then pop input and vk_x (2).
        out.push(OP_FROMALTSTACK);
        unpack6(out);
        out.push(OP_FROMALTSTACK);
        unpack6(out);
        out.push(OP_FROMALTSTACK);
        unpack2(out);
        out.extend([OP_FROMALTSTACK; 3]);
    });
    // [z, z^2, z^4, z^6, z^8, z^10, Q, rho, gc, B, A, C, input, vk_x]
    s.part("curve checks", |out| {
        out.extend([OP_TOALTSTACK; 3]);
        curve_g1(out);
        out.extend([OP_TOALTSTACK; 2]);
        curve_g1(out);
        out.extend([OP_TOALTSTACK; 2]);
        out.extend(scheduled("curve_b"));
        out.extend([OP_NOT, OP_VERIFY, OP_3, OP_EQUALVERIFY]);
        out.extend([OP_FROMALTSTACK; 7]);
    });
    // Unpack a segment's step-inverse chunk onto the altstack, first step on
    // top. The schedule fixes the number of limbs: if the witness chose it, an
    // extra limb, which is not hashed, would be read as the next class.
    let segments = schedule.segment_lengths();
    let unpack_hints = |out: &mut Vec<u8>, segment: usize| {
        out.push(OP_FROMALTSTACK);
        match segments[segment] {
            2 => unpack2(out),
            3 => unpack3(out),
            steps => panic!("a segment of {steps} steps"),
        }
        out.extend(vec![OP_TOALTSTACK; segments[segment]]);
    };
    s.part("public input and comb table", |out| {
        comb_data(out, &key);
        // Unpack the first segment's step inverses on the altstack, then push
        // acc, M, cy, cx over them (cx on top).
        unpack_hints(out, 0);
        out.extend([OP_0, OP_TOALTSTACK, OP_TOALTSTACK]);
        push_number(out, &key.start[0]);
        push_number(out, &key.start[1]);
        out.extend([OP_TOALTSTACK, OP_TOALTSTACK]);
    });
    let fp2_conj_mul = scheduled("fp2_conj_mul");
    s.part("setup", |out| {
        // Move [z..z^10, Q, rho, gc(6), B(4), A(2), C(2)] (22 items) above
        // [vx, vy, comb_data(18)], and copy vx, vy on top.
        for _ in 0..22 {
            push_index(out, 21 + 2 + COMB_DATA);
            out.push(OP_ROLL);
        }
        push_index(out, 21 + 2 + COMB_DATA);
        out.push(OP_PICK);
        push_index(out, 21 + 2 + COMB_DATA);
        out.push(OP_PICK);
        out.extend(scheduled("setup_front"));
        let eval_tower = scheduled("eval_tower");
        let frob_consts = [
            field::frobenius_class_constant(1, 0),
            field::frobenius_class_constant(1, 1),
            field::frobenius_class_constant(1, 2),
        ];
        for _ in 0..3 {
            // Map a2, a1, a0 -> b2, b1, b0 via shared fp2_conj_mul.
            push_number(out, &frob_consts[2][0]);
            push_number(out, &frob_consts[2][1]);
            out.extend(&fp2_conj_mul);
            out.extend([OP_TOALTSTACK, OP_TOALTSTACK]);
            push_number(out, &frob_consts[1][0]);
            push_number(out, &frob_consts[1][1]);
            out.extend(&fp2_conj_mul);
            out.extend([OP_TOALTSTACK, OP_TOALTSTACK]);
            push_number(out, &frob_consts[0][0]);
            push_number(out, &frob_consts[0][1]);
            out.extend(&fp2_conj_mul);
            out.extend([OP_FROMALTSTACK; 4]);
            out.extend(&eval_tower);
        }
        // Drop third(6) and duplicate (z2, z4), save u on altstack.
        out.extend([OP_2DROP, OP_2DROP, OP_2DROP, OP_ROT, OP_DROP, OP_SWAP, OP_DROP, OP_TOALTSTACK]);
        for constant in &key.alpha_beta {
            push_number(out, constant);
        }
        out.extend(scheduled("eval_ab"));
        let tail_half = scheduled("tail_half");
        // TP = tail_half(..., z); save on altstack.
        push_index(out, 23);
        out.push(OP_PICK);
        out.extend(&tail_half);
        out.push(OP_TOALTSTACK);
        // TM = tail_half(..., p - z); save on altstack, drop h1, h2, h3, fixed, pop tm, tp, u.
        push_number(out, &p);
        push_index(out, 24);
        out.extend([OP_PICK, OP_SUB]);
        out.extend(&tail_half);
        out.extend([OP_TOALTSTACK, OP_2DROP, OP_2DROP, OP_FROMALTSTACK, OP_FROMALTSTACK, OP_FROMALTSTACK]);
        // Stack: [z..cm(8), z3, uz3, vx, vy, cx, cy, B(4), ax, ay, tm, tp, u] (23 items).
        // Move (tp, tm, z3, uz3, u) below the 10 point items.
        out.extend([OP_TOALTSTACK, OP_SWAP]);
        for _ in 0..2 {
            push_index(out, 13);
            out.push(OP_ROLL);
        }
        out.push(OP_FROMALTSTACK);
        for _ in 0..10 {
            push_index(out, 14);
            out.push(OP_ROLL);
        }
        // Build [xz, uxz, yp, p-q0, p-q1, q2, q3] from [x, yp, q0, q1, q2, q3, z, u].
        let mk_block = |out: &mut Vec<u8>| {
            out.push(OP_TOALTSTACK);
            push_index(out, 6);
            out.extend([OP_ROLL, OP_MUL]);
            push_number(out, &p);
            out.extend([OP_MOD, OP_DUP, OP_FROMALTSTACK, OP_MUL]);
            push_number(out, &p);
            out.push(OP_MOD);
            push_index(out, 6);
            out.push(OP_ROLL);
            for _ in 0..2 {
                push_number(out, &p);
                push_index(out, 7);
                out.extend([OP_ROLL, OP_SUB]);
            }
            for _ in 0..2 {
                push_index(out, 6);
                out.push(OP_ROLL);
            }
        };
        let block_k = scheduled("block_k");
        // Block 2 (B, top 6 items: B(4), ax, ay): yp_b = 2p - ay.
        push_number(out, &p);
        out.extend([OP_2MUL, OP_SWAP, OP_SUB, OP_2ROT, OP_2ROT]);
        push_index(out, 22);
        out.push(OP_PICK);
        push_index(out, 11);
        out.push(OP_PICK);
        mk_block(out);
        push_index(out, 13);
        out.push(OP_PICK);
        push_index(out, 13);
        out.push(OP_PICK);
        out.extend(&block_k);
        out.extend([OP_TOALTSTACK; 10]);
        // Block 1 (delta, top 2 items: cx, cy): yp_d = cy + 2p.
        push_number(out, &p);
        out.extend([OP_2MUL, OP_ADD]);
        for constant in &key.delta {
            push_number(out, constant);
        }
        push_index(out, 20);
        out.push(OP_PICK);
        push_index(out, 9);
        out.push(OP_PICK);
        mk_block(out);
        push_index(out, 11);
        out.push(OP_PICK);
        push_index(out, 11);
        out.push(OP_PICK);
        out.extend(&block_k);
        out.extend([OP_TOALTSTACK; 10]);
        // Block 0 (gamma, top 2 items: vx, vy): yp_g = vy + 2p.
        push_number(out, &p);
        out.extend([OP_2MUL, OP_ADD]);
        for constant in &key.gamma {
            push_number(out, constant);
        }
        push_index(out, 18);
        out.push(OP_PICK);
        push_index(out, 7);
        out.push(OP_PICK);
        mk_block(out);
        push_index(out, 9);
        out.push(OP_PICK);
        push_index(out, 9);
        out.push(OP_PICK);
        out.extend(&block_k);
        // Drop u under b0(10), then restore b1(10) and b2(10).
        push_index(out, 10);
        out.extend([OP_ROLL, OP_DROP]);
        out.extend([OP_FROMALTSTACK; 20]);
        // Extract initial T1, T2, T3 from b0, b1, b2 (p - qx0, p - qx1, qy0, qy1).
        for depth in [26usize, 20, 14] {
            for _ in 0..2 {
                push_number(out, &p);
                push_index(out, depth + 1);
                out.extend([OP_PICK, OP_SUB]);
            }
            for _ in 0..2 {
                push_index(out, depth);
                out.push(OP_PICK);
            }
        }
        // Push initial pp = cm (idx 7) and pm = cp (idx 6).
        push_index(out, 46);
        out.push(OP_PICK);
        push_index(out, 48);
        out.push(OP_PICK);
    });

    let block_k = scheduled("block_k");
    let square = scheduled("square");
    // A positive digit multiplies by conj(c) = gc - w.
    let residue = [scheduled("residue_plus"), scheduled("residue_minus")];
    let tail = scheduled("tail");
    let group_end = scheduled("group_end");
    let comb_first = scheduled("comb_first");
    let comb_second = scheduled("comb_second");
    let inverse = [scheduled("inverse_tangent"), scheduled("inverse_chord")];
    let pairs = |name: &str| std::array::from_fn::<_, 3, _>(|pair| scheduled(&format!("{name}{pair}")));
    let double = pairs("double");
    let add = [pairs("add_plus"), pairs("add_minus")];
    let psi_consts = field::psi_constants();
    let mut psi = Vec::new();
    push_number(&mut psi, &psi_consts[1][0]);
    push_number(&mut psi, &psi_consts[1][1]);
    psi.extend(&fp2_conj_mul);
    psi.push(OP_2SWAP);
    push_number(&mut psi, &psi_consts[0][0]);
    push_number(&mut psi, &psi_consts[0][1]);
    psi.extend(&fp2_conj_mul);
    psi.push(OP_2SWAP);

    // A tangent step starts with a comb round. Every step takes one hinted
    // inverse for the round and the three pairs; the derived inverses wait on
    // the altstack. Altstack invariant between steps (top to bottom): cx, cy, M, acc, h...
    let step = |s: &mut Builder, chord: bool, label: &'static str, fragment: &[Vec<u8>; 3]| {
        if !chord {
            s.part("vk_x comb", |out| {
                out.extend([OP_FROMALTSTACK; 3]);
                comb_select(out, 1 + STATE);
                out.extend(&comb_first);
            });
            s.part("step inverses", |out| {
                // Altstack top: 2M, acc, h. Keep 2M over acc and leave h on top.
                out.extend([OP_FROMALTSTACK; 3]);
                out.extend([OP_SWAP, OP_TOALTSTACK, OP_SWAP, OP_TOALTSTACK]);
                out.extend(&inverse[0]);
                out.extend([OP_1, OP_EQUALVERIFY]);
            });
            s.part("vk_x comb", |out| {
                out.extend(&comb_second);
                // Keep inv0 on the main stack; push cy_, cx_, inv2, inv1 to altstack.
                out.extend([OP_TOALTSTACK; 4]);
            });
        } else {
            s.part("step inverses", |out| {
                // cx, cy, M, acc sit over the hint.
                out.extend([OP_FROMALTSTACK; 5]);
                out.extend([OP_SWAP, OP_TOALTSTACK].repeat(4));
                out.extend(&inverse[1]);
                out.extend([OP_1, OP_EQUALVERIFY]);
                // Keep (dx0_0, dx1_0, inv0) on the main stack; push pairs 1 and 2 to altstack.
                out.extend([OP_TOALTSTACK; 6]);
            });
        }
        s.part(label, |out| {
            for (k, pair) in fragment.iter().enumerate() {
                if k > 0 {
                    out.push(OP_FROMALTSTACK);
                    if chord {
                        out.extend([OP_FROMALTSTACK; 2]);
                    }
                }
                out.extend(pair);
            }
        });
    };
    let mut segment = 0;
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
                    out.extend([OP_TOALTSTACK; 14]);
                    for (i, depth) in [28usize, 18, 8].into_iter().enumerate() {
                        out.extend([OP_2DROP, OP_DROP]);
                        out.extend(&psi);
                        push_index(out, depth);
                        out.push(OP_PICK);
                        push_index(out, depth);
                        out.push(OP_PICK);
                        out.extend(&block_k);
                        if i < 2 {
                            out.extend([OP_TOALTSTACK; 10]);
                        }
                    }
                    out.extend([OP_FROMALTSTACK; 34]);
                });
                step(&mut s, true, "chord steps", &add[if sign > 0 { 0 } else { 1 }]);
            }
            Op::GroupEnd => {
                segment += 1;
                s.part("group boundaries", |out| {
                    // Altstack top: cx, cy, M, acc, g_chunk. Tuck M onto altstack during group_end.
                    out.extend([OP_FROMALTSTACK; 5]);
                    out.extend([OP_ROT, OP_TOALTSTACK]);
                    unpack6(out);
                    out.extend(&group_end);
                    out.push(OP_FROMALTSTACK);
                    // Unpack the next segment's step inverses before pushing acc, M, cy, cx back.
                    unpack_hints(out, segment);
                    out.extend([OP_SWAP, OP_TOALTSTACK, OP_TOALTSTACK, OP_TOALTSTACK, OP_TOALTSTACK]);
                })
            }
            Op::Tail => s.part("tail factors", |out| out.extend(&tail)),
        }
    }

    s.part("final checks", |out| {
        // Stack: [vx(0), vy(1), comb_data(2..19), rhs(19), rho(20), ..., pp(75), pm(76)]
        // Altstack top: cx, cy, M, acc -> drop M and save acc for the final OP_EQUAL check.
        out.extend([OP_FROMALTSTACK; 4]);
        out.extend([OP_TOALTSTACK, OP_DROP]);
        let state = 2 + COMB_DATA + 1;
        let rem = FINAL_INPUTS - 3;
        // 1. Check cy == vy and cx == vx (stack size 80 -> 79 -> 78).
        push_index(out, FINAL_INPUTS - 3);
        out.extend([OP_PICK, OP_EQUAL, OP_VERIFY]);
        push_index(out, FINAL_INPUTS - 3);
        out.extend([OP_PICK, OP_EQUAL, OP_VERIFY]);
        // 2. Check x(T3) + psi(qx_b) == 0 mod p (reusing fp2_conj_mul and psi_consts[0]).
        let qx0_idx = state + C_LEN + 2 * FIXED + 3;
        let t3_x0_idx = state + C_LEN + T_REGION + 8;
        push_index(out, (rem - 1) - qx0_idx);
        out.push(OP_PICK);
        push_index(out, (rem - 1) - qx0_idx);
        out.push(OP_PICK);
        push_number(out, &psi_consts[0][0]);
        push_number(out, &psi_consts[0][1]);
        out.extend(&fp2_conj_mul);
        // Top is [..., psi_x0, psi_x1] (size rem + 2).
        push_index(out, (rem + 1) - (t3_x0_idx + 1));
        out.extend([OP_PICK, OP_ADD]);
        push_number(out, &p);
        out.extend([OP_MOD, OP_NOT, OP_VERIFY]);
        push_index(out, rem - t3_x0_idx);
        out.extend([OP_PICK, OP_ADD]);
        push_number(out, &p);
        out.extend([OP_MOD, OP_NOT, OP_VERIFY]);
        // 3. Check (acc * rho + pp + p - pm) mod p == rhs (leaves final bool on stack).
        out.push(OP_FROMALTSTACK);
        push_index(out, rem - state);
        out.extend([OP_PICK, OP_MUL]);
        push_index(out, 2);
        out.extend([OP_PICK, OP_ADD]);
        push_number(out, &p);
        out.extend([OP_ADD, OP_OVER, OP_SUB]);
        push_number(out, &p);
        out.push(OP_MOD);
        push_index(out, rem - (2 + COMB_DATA));
        out.extend([OP_PICK, OP_EQUAL, OP_TOALTSTACK]);
        out.extend([OP_2DROP].repeat(rem / 2));
        out.extend([OP_DROP].repeat(rem % 2));
        out.push(OP_FROMALTSTACK);
    });
    (s.out, s.parts)
}
