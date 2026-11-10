//! The residue witness that replaces the final exponentiation.
//!
//! For the Miller value `f` of a valid statement, `f^((p^12 - 1)/r) = 1`. The
//! spender supplies `c` with `c^lambda = f s`, where
//! `lambda = 6x + 2 + p - p^2 + p^3` is a multiple of `r` and `s` is a 27th
//! root of unity, which lies in Fp6 (Novakovic and Eagen, "On Proving
//! Pairings", ePrint 2024/640). The verifier only uses the class of `c`
//! modulo Fp6*, so `s` drops out.

use ark_bn254::{Fq, Fq12, Fq2, Fq6};
use ark_ff::{Field, One, Zero};
use num_bigint::BigUint;

use crate::field::{p, r, X};

/// A primitive 27th root of unity. Its only nonzero coordinate is `c0.c2`.
fn root27() -> Fq12 {
    let c = |decimal: &str| Fq::from(BigUint::parse_bytes(decimal.as_bytes(), 10).unwrap());
    let a = c("18017241959182010774688792132341824651274886350515952296967734324480226243499");
    let b = c("8310587989442958350646884634893221121607168288938349542082022013494928077472");
    Fq12::new(Fq6::new(Fq2::zero(), Fq2::zero(), Fq2::new(a, b)), Fq6::zero())
}

fn pow(value: &Fq12, exponent: &BigUint) -> Fq12 {
    value.pow(exponent.to_u64_digits())
}

pub fn lambda() -> BigUint {
    let p = p();
    BigUint::from(6 * X as u128 + 2) + &p + p.pow(3) - p.pow(2)
}

/// `c` with `c^lambda = f s` for a 27th root of unity `s`, or `None` when `f`
/// is not an `r`-th power residue (a false statement).
pub fn residue_witness(f: &Fq12) -> Option<Fq12> {
    let (p, r) = (p(), r());
    let order = p.pow(12) - 1u32;
    let lambda = lambda();
    let root = root27();

    // Scale f by a power of the 27th root so that it becomes a cube.
    let (s, scaled) = [Fq12::one(), root, root.square()]
        .into_iter()
        .map(|s| (s, *f * s))
        .find(|(_, scaled)| pow(scaled, &(&order / 3u32)).is_one())?;
    if !pow(&scaled, &(&order / &r)).is_one() {
        return None;
    }
    // lambda = 3 r m with m prime to the group order: undo r and m.
    let m = &lambda / (&r * 3u32);
    let undo_r = r.modinv(&(&order / &r)).unwrap();
    let undo_m = m.modinv(&order).unwrap();
    let cube = pow(&pow(&scaled, &undo_r), &undo_m);
    // A cube root, corrected by a power of the 27th root.
    let u = &order / 27u32;
    let k = if &u % 3u32 == BigUint::from(2u32) { 1u32 } else { 2 };
    let target = pow(&cube, &u);
    let j = (0u32..9).find(|j| pow(&root, &BigUint::from(3 * j)) == target)?;
    let correction = (27 - k * j % 27) % 27;
    let c = pow(&cube, &((u * k + 1u32) / 3u32)) * pow(&root, &BigUint::from(correction));
    assert_eq!(pow(&c, &lambda), *f * s);
    Some(c)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lambda_is_a_multiple_of_r() {
        assert_eq!(lambda() % r(), BigUint::from(0u32));
    }

    #[test]
    fn root27_has_order_27() {
        let root = root27();
        assert!(pow(&root, &BigUint::from(27u32)).is_one());
        assert!(!pow(&root, &BigUint::from(9u32)).is_one());
    }
}
