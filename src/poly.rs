//! Fp12 as `Fp[w] / P12(w)` with `P12 = w^12 - 18 w^6 + 82`, and its classes
//! modulo Fp6.
//!
//! arkworks builds Fp12 as `Fp6[w]/(w^2 - v)`, `Fp6 = Fp2[v]/(v^3 - xi)`,
//! `Fp2 = Fp[u]/(u^2 + 1)` with `xi = 9 + u`. So `v = w^2`, `u = w^6 - 9`, and
//! `w` has minimal polynomial `(w^6 - 9)^2 + 1 = P12`. The coordinate
//! `c_i.c_j` of an arkworks element holds `w^(2j + i)`.

use ark_bn254::{Fq, Fq12, Fq2, Fq6};
use ark_ff::Field;
use num_bigint::BigUint;
use num_traits::{One, Zero};

use crate::field::{fq2, p};

/// A polynomial over Fp, lowest coefficient first.
pub type Poly = Vec<BigUint>;

pub fn mul(a: &Poly, b: &Poly) -> Poly {
    let p = p();
    let mut out = vec![BigUint::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        if x.is_zero() {
            continue;
        }
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out.iter().map(|c| c % &p).collect()
}

/// `a(w) - a(-w)`: twice the odd part.
pub fn twice_odd_part(a: &Poly) -> Poly {
    let p = p();
    a.iter()
        .enumerate()
        .map(|(i, c)| {
            if i % 2 == 1 {
                c * 2u32 % &p
            } else {
                BigUint::zero()
            }
        })
        .collect()
}

/// Quotient and remainder of `a` by the monic `w^shift P12(w)`.
pub fn div_p12(a: &Poly, shift: usize) -> (Poly, Poly) {
    let p = p();
    let top = 12 + shift;
    let mut rem = a.clone();
    let mut quotient = vec![BigUint::zero(); a.len().saturating_sub(top).max(1)];
    for i in (top..rem.len()).rev() {
        let c = std::mem::take(&mut rem[i]);
        if c.is_zero() {
            continue;
        }
        rem[i - 6] = (&rem[i - 6] + &c * 18u32) % &p;
        rem[i - 12] = (&rem[i - 12] + &p - &c * 82u32 % &p) % &p;
        quotient[i - top] = c;
    }
    rem.truncate(top.min(rem.len()));
    (quotient, rem)
}

/// `a` modulo `P12`, with 12 coefficients.
pub fn reduce(a: &Poly) -> Poly {
    let mut rem = div_p12(a, 0).1;
    rem.resize(12, BigUint::zero());
    rem
}

/// The coefficients at `w^e` and `w^(e + 6)` of the Fp2 element `c` times `w^e`.
fn spread(c: Fq2) -> [BigUint; 2] {
    let p = p();
    let [a, b] = fq2(c);
    [(&a + &p * 9u32 - &b * 9u32) % &p, b]
}

fn coordinates(value: &Fq12) -> [Fq2; 6] {
    let (c0, c1) = (value.c0, value.c1);
    [c0.c0, c1.c0, c0.c1, c1.c1, c0.c2, c1.c2]
}

pub fn from_fq12(value: &Fq12) -> Poly {
    let mut poly = vec![BigUint::zero(); 12];
    for (e, c) in coordinates(value).into_iter().enumerate() {
        let [low, high] = spread(c);
        poly[e] = low;
        poly[e + 6] = high;
    }
    poly
}

pub fn to_fq12(poly: &Poly) -> Fq12 {
    let poly = reduce(poly);
    let c: Vec<Fq2> = (0..6)
        .map(|e| {
            let high = Fq::from(poly[e + 6].clone());
            Fq2::new(Fq::from(poly[e].clone()) + high * Fq::from(9u32), high)
        })
        .collect();
    Fq12::new(Fq6::new(c[0], c[2], c[4]), Fq6::new(c[1], c[3], c[5]))
}

/// The class of `value` modulo Fp6*: the coefficients of `g` in `v = w^2`
/// with `value = (g(w^2) + w) * (an element of Fp6)`.
pub fn class(value: &Poly) -> [BigUint; 6] {
    let element = to_fq12(value);
    let odd = element
        .c1
        .inverse()
        .expect("the class of an element of Fp6 is undefined");
    let g = element.c0 * odd;
    let mut out: [BigUint; 6] = std::array::from_fn(|_| BigUint::zero());
    for (k, c) in [g.c0, g.c1, g.c2].into_iter().enumerate() {
        let [low, high] = spread(c);
        out[k] = low;
        out[k + 3] = high;
    }
    out
}

/// `g(w^2) + sign * w`.
pub fn class_poly(g: &[BigUint; 6], sign: i8) -> Poly {
    let mut poly = vec![BigUint::zero(); 11];
    for (k, c) in g.iter().enumerate() {
        poly[2 * k] = c.clone();
    }
    poly[1] = if sign > 0 { BigUint::one() } else { p() - 1u32 };
    poly
}

/// `poly += by * c w^e` for an Fp2 element `c = c0 + c1 u`.
pub fn add_fp2_term(poly: &mut Poly, c: [&BigUint; 2], e: usize, by: &BigUint) {
    let p = p();
    if poly.len() < e + 7 {
        poly.resize(e + 7, BigUint::zero());
    }
    let low = (c[0] + &p * 9u32 - c[1] * 9u32) % &p;
    poly[e] = (&poly[e] + low * by) % &p;
    poly[e + 6] = (&poly[e + 6] + c[1] * by) % &p;
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::UniformRand;

    /// The map to polynomials is a ring isomorphism onto `Fp[w]/P12`.
    #[test]
    fn fq12_is_fp_modulo_p12() {
        let mut rng = ark_std::test_rng();
        for _ in 0..4 {
            let (a, b) = (Fq12::rand(&mut rng), Fq12::rand(&mut rng));
            assert_eq!(to_fq12(&from_fq12(&a)), a);
            assert_eq!(reduce(&mul(&from_fq12(&a), &from_fq12(&b))), from_fq12(&(a * b)));
        }
    }

    /// `class` finds the representative `g + w` of a class.
    #[test]
    fn class_representative() {
        let mut rng = ark_std::test_rng();
        let (a, s) = (Fq12::rand(&mut rng), Fq6::rand(&mut rng));
        let scaled = a * Fq12::new(s, Fq6::zero());
        let g = class(&from_fq12(&a));
        assert_eq!(class(&from_fq12(&scaled)), g);
        let representative = to_fq12(&class_poly(&g, 1));
        assert_eq!(representative.c1, Fq6::one());
        assert_eq!(class(&from_fq12(&representative)), g);
    }
}
