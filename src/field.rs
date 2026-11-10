//! BN254 constants, and conversions from arkworks elements to the numbers the
//! script works with.

use ark_bn254::{Fq, Fq2, Fr, G1Affine, G2Affine};
use ark_ec::short_weierstrass::SWCurveConfig;
use ark_ec::AffineRepr;
use ark_ff::{Field, PrimeField};
use num_bigint::BigUint;
use num_traits::{One, Zero};

/// The BN254 parameter `x`.
pub const X: u64 = 4_965_661_367_192_848_881;

/// `6x + 2` in signed binary, most significant digit first, without its
/// leading 1: the optimal ate Miller loop.
pub const ATE_NAF: [i8; 65] = [
    0, -1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0,
    0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0, 0, 0,
];

/// The base field modulus `p`.
pub fn p() -> BigUint {
    Fq::MODULUS.into()
}

/// The group order `r`.
pub fn r() -> BigUint {
    Fr::MODULUS.into()
}

pub fn fq(value: Fq) -> BigUint {
    value.into_bigint().into()
}

pub fn fq2(value: Fq2) -> [BigUint; 2] {
    [fq(value.c0), fq(value.c1)]
}

pub fn fr(value: Fr) -> BigUint {
    value.into_bigint().into()
}

/// `x, y` of a G1 point. The script has no encoding for the point at infinity.
pub fn g1(point: &G1Affine) -> [BigUint; 2] {
    let (x, y) = point
        .xy()
        .expect("the point at infinity has no affine coordinates");
    [fq(*x), fq(*y)]
}

/// `x0, x1, y0, y1` of a G2 point, with `x = x0 + x1 u`.
pub fn g2(point: &G2Affine) -> [BigUint; 4] {
    let (x, y) = point
        .xy()
        .expect("the point at infinity has no affine coordinates");
    let ([x0, x1], [y0, y1]) = (fq2(*x), fq2(*y));
    [x0, x1, y0, y1]
}

/// A number as a stack item: little endian, without trailing zero bytes.
pub fn item(value: &BigUint) -> Vec<u8> {
    if value.is_zero() {
        Vec::new()
    } else {
        value.to_bytes_le()
    }
}

pub fn sub_mod(a: &BigUint, b: &BigUint) -> BigUint {
    let p = p();
    ((a % &p) + &p - (b % &p)) % &p
}

pub fn invert(value: &BigUint) -> BigUint {
    let p = p();
    value.modpow(&(&p - 2u32), &p)
}

/// The Fp2 non-residue `xi = 9 + u` of the tower.
fn xi() -> Fq2 {
    Fq2::new(Fq::from(9u32), Fq::one())
}

fn xi_pow(exponent: &BigUint) -> [BigUint; 2] {
    fq2(xi().pow(exponent.to_u64_digits()))
}

/// The twist's curve constant `b' = 3 / xi`.
pub fn twist_b() -> [BigUint; 2] {
    fq2(ark_bn254::g2::Config::COEFF_B)
}

/// `psi(x, y) = (conj(x) cx, conj(y) cy)`: `[cx, cy] = [xi^((p-1)/3), xi^((p-1)/2)]`.
pub fn psi_constants() -> [[BigUint; 2]; 2] {
    let p = p();
    [xi_pow(&((&p - 1u32) / 3u32)), xi_pow(&((&p - 1u32) / 2u32))]
}

/// `xi^((2k - 1)(p^n - 1)/6)`: the factor of the coordinate `v^k` of `g` in
/// the class of `(g + w)^(p^n)` (for `k = 0`, `xi^(-(p^n - 1)/6)`).
pub fn frobenius_class_constant(n: u32, k: usize) -> [BigUint; 2] {
    let p = p();
    let order = &p * &p - 1u32;
    let step = (p.pow(n) - 1u32) / 6u32 % &order;
    let exponent = if k == 0 {
        (&order - &step) % &order
    } else {
        step * BigUint::from(2 * k - 1) % &order
    };
    xi_pow(&exponent)
}

/// `(a0 + a1 u)(b0 + b1 u)` with `u^2 = -1`.
pub fn fp2_mul(a: &[BigUint; 2], b: &[BigUint; 2]) -> [BigUint; 2] {
    let p = p();
    [
        sub_mod(&(&a[0] * &b[0]), &(&a[1] * &b[1])),
        (&a[0] * &b[1] + &a[1] * &b[0]) % &p,
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ate_naf_is_six_x_plus_two() {
        let mut value = num_bigint::BigInt::one();
        for digit in ATE_NAF {
            value = value * 2 + digit;
        }
        assert_eq!(value, num_bigint::BigInt::from(6 * X as u128 + 2));
    }
}
