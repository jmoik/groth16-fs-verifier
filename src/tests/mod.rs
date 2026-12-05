//! End-to-end tests on Bitcoin Core's interpreter. Every test that runs a
//! script needs `BITCOIN_UTIL`, and `schedules_are_current` needs `gsr` (on
//! the path or as `GSR`; see the README).

mod evalscript;
mod fixtures;

use ark_bn254::{g2, Bn254, Fq, Fq12, Fq2, Fq6, Fr, G2Affine};
use ark_ec::pairing::Pairing;
use ark_ec::short_weierstrass::SWCurveConfig;
use ark_ec::CurveGroup;
use ark_ff::{Field, One, Zero};
use ark_groth16::{Proof, VerifyingKey};
use num_bigint::BigUint;
use sha2::{Digest, Sha256};

use self::evalscript::{eval, Eval};
use crate::field::{fr, p, r};
use crate::poly::{self, Poly};
use crate::opcodes::{OP_DROP, OP_EQUALVERIFY, OP_PICK};
use crate::program::push_number;
use crate::residue::residue_witness;
use crate::script::{quotient_chunks, scheduled, Op, Schedule};
use crate::witness::prove;
use crate::{fold_input, labelled_script, listings, verifier_script, vk_x, witness, Witness};

const BUDGET: u64 = 1_000_000_000;
const FINAL_IDENTITY_FAILS: &str =
    "Script evaluated without error but finished with a false/empty top stack element";
const VERIFY_FAILS: &str = "Script failed an OP_VERIFY operation";
const EQUALVERIFY_FAILS: &str = "Script failed an OP_EQUALVERIFY operation";
const CLEANSTACK_FAILS: &str = "Stack size must be exactly one after execution";

/// The SP1 statement with the nonce folded into the key: one input, the digest.
fn sp1() -> (VerifyingKey<Bn254>, Proof<Bn254>, Fr) {
    let statement = fixtures::sp1();
    assert!(statement.verifies());
    let [digest, nonce] = statement.inputs[..] else {
        unreachable!()
    };
    assert!(nonce.is_zero(), "the proof's nonce is zero");
    (fold_input(&statement.vk, &nonce), statement.proof, digest)
}

fn run(vk: &VerifyingKey<Bn254>, stack: &[Vec<u8>]) -> Eval {
    eval(&verifier_script(vk), stack, BUDGET)
}

/// The index of the part whose check rejects the witness, or `None` if the
/// script runs to the final identity. Execution stops at the first failing
/// check, so a prefix of the script fails exactly when it contains that check;
/// a prefix that passes ends with a false top item or an unclean stack.
fn failing_index(vk: &VerifyingKey<Bn254>, stack: &[Vec<u8>]) -> Option<usize> {
    let (script, parts) = labelled_script(vk);
    let passes = |end: usize| {
        matches!(
            eval(&script[..end], stack, BUDGET).error.as_deref(),
            None | Some(FINAL_IDENTITY_FAILS | CLEANSTACK_FAILS)
        )
    };
    let first = parts.partition_point(|part| passes(part.end));
    (first < parts.len()).then_some(first)
}

/// The label of the part whose check rejects the witness (see [`failing_index`]).
fn failing_part(vk: &VerifyingKey<Bn254>, stack: &[Vec<u8>]) -> Option<&'static str> {
    failing_index(vk, stack).map(|index| labelled_script(vk).1[index].label)
}

/// The kind of every witness item, deepest first.
fn item_kinds() -> Vec<&'static str> {
    let schedule = Schedule::new();
    let mut kinds = vec!["quotient Q"; quotient_chunks(schedule.quotient)];
    kinds.push("residue class");
    kinds.extend(["proof A, B, C"; 2]);
    kinds.push("public input");
    kinds.extend(["claimed vk_x"; 2]);
    for _ in 0..schedule.groups {
        kinds.extend(["step inverses", "group classes"]);
    }
    kinds.push("step inverses");
    kinds
}

/// The residue witness of a valid statement.
fn honest_residue(vk: &VerifyingKey<Bn254>, proof: &Proof<Bn254>, input: &Fr) -> Fq12 {
    let f = Bn254::multi_miller_loop(
        [-proof.a, vk.alpha_g1, vk_x(vk, &fr(*input)), proof.c],
        [proof.b, vk.beta_g2, vk.gamma_g2, vk.delta_g2],
    );
    residue_witness(&f.0).unwrap()
}

/// The proof spends the script, and flipping one bit of any witness item
/// makes it fail. With `GROTH16_EXPORT_DIR` set, writes `label.hex` (the
/// script after an `OP_DROP` for a padding item), `label-request.json` (an
/// evalscript request with a one-byte padding item) and `label-parts.txt`
/// (the script's labelled byte ranges).
fn accepts(label: &str, vk: &VerifyingKey<Bn254>, proof: &Proof<Bn254>, input: &Fr) {
    let (script, parts) = labelled_script(vk);
    let witness = witness(vk, proof, input);
    assert!(witness.consistent);
    let result = eval(&script, &witness.stack, BUDGET);
    assert!(result.success, "{:?}", result.error);
    let bytes: usize = witness.stack.iter().map(|item| item.len() + 1).sum();
    eprintln!(
        "{label}: script {} B, witness {} items / {bytes} B, {} varops",
        script.len(),
        witness.stack.len(),
        result.varops
    );
    for index in 0..witness.stack.len() {
        let mut stack = witness.stack.clone();
        match stack[index].first_mut() {
            Some(byte) => *byte ^= 1,
            None => stack[index].push(1),
        }
        assert!(
            !eval(&script, &stack, BUDGET).success,
            "flipped item {index} was accepted"
        );
    }

    let Some(dir) = std::env::var_os("GROTH16_EXPORT_DIR") else {
        return;
    };
    let dir = std::path::PathBuf::from(dir);
    std::fs::create_dir_all(&dir).unwrap();
    let funded: Vec<u8> = [OP_DROP].into_iter().chain(script).collect();
    let mut stack = witness.stack.clone();
    stack.push(vec![0]);
    let request = evalscript::request(&funded, &stack, 4_000_000_000);
    std::fs::write(dir.join(format!("{label}.hex")), evalscript::hex(&funded)).unwrap();
    std::fs::write(dir.join(format!("{label}-request.json")), request.to_string()).unwrap();
    let parts: String = parts
        .iter()
        .map(|part| format!("{} {} {}\n", part.start + 1, part.end + 1, part.label))
        .collect();
    std::fs::write(dir.join(format!("{label}-parts.txt")), parts).unwrap();
}

#[test]
fn sp1_proof_accepts() {
    let (vk, proof, digest) = sp1();
    accepts("sp1", &vk, &proof, &digest);
}

/// The script depends on the key only: two proofs of different statements
/// spend the same script.
#[test]
fn toy_proofs_accept() {
    let [first, second] = fixtures::toy();
    assert!(first.verifies() && second.verifies());
    assert_ne!(first.inputs, second.inputs);
    assert_eq!(verifier_script(&first.vk), verifier_script(&second.vk));
    accepts("toy", &first.vk, &first.proof, &first.inputs[0]);
    let witness = witness(&second.vk, &second.proof, &second.inputs[0]);
    assert!(witness.consistent);
    let result = run(&second.vk, &witness.stack);
    assert!(result.success, "{:?}", result.error);
}

/// A false statement has no residue witness. The spender's best attempt, the
/// residue witness of the true statement, fails the final identity. The false
/// statements are other inputs, and the proof under a key with another nonce
/// folded in.
#[test]
fn false_statement_rejects() {
    let (vk, proof, digest) = sp1();
    let residue = honest_residue(&vk, &proof, &digest);
    let statement = fixtures::sp1();
    let other = fold_input(&statement.vk, &(statement.inputs[1] + Fr::one()));
    for (key, input) in [(&vk, digest + Fr::one()), (&vk, Fr::zero()), (&other, digest)] {
        let f = Bn254::multi_miller_loop(
            [-proof.a, key.alpha_g1, vk_x(key, &fr(input)), proof.c],
            [proof.b, key.beta_g2, key.gamma_g2, key.delta_g2],
        );
        assert!(residue_witness(&f.0).is_none());
        let witness = prove(key, &proof, &fr(input), Some(residue), None, None);
        assert!(!witness.consistent);
        assert_eq!(
            run(key, &witness.stack).error.as_deref(),
            Some(FINAL_IDENTITY_FAILS)
        );
    }
}

/// A square root in Fp6, whose 2-adicity is 4: `a^((t+1)/2)` is off by a
/// 16th root of unity.
fn sqrt6(a: Fq6) -> Option<Fq6> {
    let order = p().pow(6) - 1u32;
    let s = order.trailing_zeros().unwrap();
    let t = &order >> s;
    let pow = |x: &Fq6, e: &BigUint| x.pow(e.to_u64_digits());
    let nonresidue = (1u64..)
        .map(|k| Fq6::new(Fq2::new(Fq::from(k), Fq::one()), Fq2::one(), Fq2::zero()))
        .find(|n| !pow(n, &(&order >> 1)).is_one())
        .unwrap();
    let unity = pow(&nonresidue, &t);
    let mut root = pow(&a, &((t + 1u32) >> 1));
    for _ in 0..1u64 << s {
        if root.square() == a {
            return Some(root);
        }
        root *= unity;
    }
    None
}

/// The weights rho^j keep the group relations apart. For a false statement
/// the last relation fails; choosing the class at the last boundary so that
/// the last two relations' odd parts cancel (a quadratic over Fp6, since the
/// last group squares once) makes their unweighted sum vanish modulo P12. The
/// weighted sum does not, and the script rejects the witness.
#[test]
fn cancelling_relations_reject() {
    let (vk, proof, digest) = sp1();
    let residue = honest_residue(&vk, &proof, &digest);
    let at = item_kinds().iter().rposition(|kind| *kind == "group classes").unwrap();
    let value = |class: &[BigUint; 6], sign| poly::to_fq12(&poly::class_poly(class, sign));
    let v = Fq6::new(Fq2::zero(), Fq2::one(), Fq2::zero());
    let forged = (1u64..)
        .find_map(|k| {
            let input = fr(digest + Fr::from(k));
            let honest = prove(&vk, &proof, &input, Some(residue), None, None);
            let g: [BigUint; 6] =
                std::array::from_fn(|i| BigUint::from_bytes_le(&honest.stack[at][32 * i..32 * (i + 1)]));
            // before = a (g - w) and last = (g + w)^2 y. With g replaced by x,
            // the odd part y1 x^2 + (a1 + 2 y0) x + v y1 - a0 must vanish.
            let [.., before, last] = &honest.relations[..] else { unreachable!() };
            let a = poly::to_fq12(before) * value(&g, -1).inverse().unwrap();
            let y = poly::to_fq12(last) * value(&g, 1).square().inverse().unwrap();
            let b = a.c1 + y.c0.double();
            let c = v * y.c1 - a.c0;
            let root = sqrt6(b.square() - (y.c1 * c).double().double())?;
            let x = (root - b) * y.c1.double().inverse().unwrap();
            let class = poly::class(&poly::from_fq12(&Fq12::new(x, Fq6::one())));
            Some(prove(&vk, &proof, &input, Some(residue), None, Some(class)))
        })
        .unwrap();
    let odd = |relation: &Poly| poly::to_fq12(relation).c1;
    assert!(!odd(forged.relations.last().unwrap()).is_zero());
    assert!(forged.relations.iter().map(odd).sum::<Fq6>().is_zero());
    assert!(!forged.consistent);
    assert_eq!(
        run(&vk, &forged.stack).error.as_deref(),
        Some(FINAL_IDENTITY_FAILS)
    );
}

/// A, B or C off its curve fails the curve checks.
#[test]
fn off_curve_points_reject() {
    let (vk, proof, digest) = sp1();
    let residue = honest_residue(&vk, &proof, &digest);
    let (mut a, mut c) = (proof.a, proof.c);
    a.y += Fq::one();
    c.y += Fq::one();
    // B on y^2 = x^3 + b' + delta. The script checks (y^2 - x^3) xi = 3, which
    // is then 3 + delta xi: off in the real limb only for delta = 1/xi, and in
    // the imaginary limb only for delta = u/xi.
    let near_twist = |delta: Fq2| {
        (1u64..)
            .find_map(|k| {
                let x = Fq2::new(Fq::from(k), Fq::zero());
                let y = (x * x * x + g2::Config::COEFF_B + delta).sqrt()?;
                Some(G2Affine::new_unchecked(x, y))
            })
            .unwrap()
    };
    let xi_inverse = Fq2::new(Fq::from(9u64), Fq::one()).inverse().unwrap();
    let b_real = near_twist(xi_inverse);
    let b_imaginary = near_twist(Fq2::new(Fq::zero(), Fq::one()) * xi_inverse);
    for (bad, error) in [
        (Proof { a, ..proof.clone() }, EQUALVERIFY_FAILS),
        (Proof { b: b_real, ..proof.clone() }, EQUALVERIFY_FAILS),
        (Proof { b: b_imaginary, ..proof.clone() }, VERIFY_FAILS),
        (Proof { c, ..proof.clone() }, EQUALVERIFY_FAILS),
    ] {
        let witness = prove(&vk, &bad, &fr(digest), Some(residue), None, None);
        assert_eq!(failing_part(&vk, &witness.stack), Some("curve checks"));
        assert_eq!(run(&vk, &witness.stack).error.as_deref(), Some(error));
    }
}

/// The script draws rho and z from the SHA256 chain the README specifies:
/// `h <- SHA256(item || h)` for each item from the top of the stack down,
/// except the step inverses and the claimed `vk_x`; rho before the quotient,
/// z after it.
#[test]
fn challenges_follow_the_transcript() {
    let (vk, proof, digest) = sp1();
    let witness = witness(&vk, &proof, &digest);
    let number = |state: &[u8]| BigUint::from_bytes_le(state) % p();
    let (mut state, mut rho) = (Vec::new(), None);
    for (item, kind) in witness.stack.iter().zip(item_kinds()).rev() {
        if kind == "quotient Q" && rho.is_none() {
            rho = Some(number(&state));
        }
        if !matches!(kind, "step inverses" | "claimed vk_x") {
            state = Sha256::digest([&item[..], &state[..]].concat()).to_vec();
        }
    }
    // After the challenges: z, z^2, z^4, z^6, z^8, z^10, Q(z^2), rho, then 17 items above them.
    let (script, parts) = labelled_script(&vk);
    let end = parts.iter().find(|part| part.label == "challenges").unwrap().end;
    let mut probe = script[..end].to_vec();
    for (depth, value) in [(24u32, number(&state)), (17, rho.unwrap())] {
        push_number(&mut probe, &BigUint::from(depth));
        probe.push(OP_PICK);
        push_number(&mut probe, &value);
        probe.push(OP_EQUALVERIFY);
    }
    let error = eval(&probe, &witness.stack, BUDGET).error;
    assert_eq!(error.as_deref(), Some(CLEANSTACK_FAILS));
}

/// A wrong step inverse fails its own step's check, in a tangent step and in
/// a chord step.
#[test]
fn wrong_step_inverse_rejects() {
    let (vk, proof, digest) = sp1();
    let honest = witness(&vk, &proof, &digest);
    let inverses: Vec<usize> = (item_kinds().iter().enumerate())
        .filter_map(|(index, kind)| (*kind == "step inverses").then_some(index))
        .collect();
    let checks: Vec<usize> = (labelled_script(&vk).1.iter().enumerate())
        .filter_map(|(index, part)| (part.label == "step inverses").then_some(index))
        .collect();
    let schedule = Schedule::new();
    let steps: Vec<&Op> = (schedule.ops.iter())
        .filter(|op| matches!(op, Op::Double | Op::Add(_) | Op::PostAdd(_)))
        .collect();
    let tangent = (0..steps.len()).find(|&step| matches!(steps[step], Op::Double)).unwrap();
    let chord = (0..steps.len()).find(|&step| !matches!(steps[step], Op::Double)).unwrap();
    let seg_lens = schedule.segment_lengths();
    let step_loc = |step: usize| -> (usize, usize) {
        let mut s = step;
        for (chunk, &len) in seg_lens.iter().enumerate() {
            if s < len {
                return (inverses[chunk], s * 32);
            }
            s -= len;
        }
        unreachable!()
    };
    for step in [tangent, chord] {
        let mut stack = honest.stack.clone();
        let (idx, offset) = step_loc(step);
        stack[idx][offset] ^= 1;
        assert_eq!(failing_index(&vk, &stack), Some(checks[step]));
    }
}

/// A spender who claims the `vk_x` of the true statement but supplies another
/// input gets every pairing relation right; only the comparison with the
/// comb's result catches it.
#[test]
fn claimed_vkx_must_match_input() {
    let (vk, proof, digest) = sp1();
    let claimed = vk_x(&vk, &fr(digest));
    for wrong in [digest + Fr::one(), Fr::zero()] {
        let witness = prove(&vk, &proof, &fr(wrong), None, Some(claimed), None);
        assert!(witness.consistent, "the pairing relations hold for the claim");
        assert_eq!(run(&vk, &witness.stack).error.as_deref(), Some(VERIFY_FAILS));
    }
    // A claim off by one coordinate fails that coordinate's comparison.
    let residue = honest_residue(&vk, &proof, &digest);
    let (mut x_off, mut y_off) = (claimed, claimed);
    x_off.x += Fq::one();
    y_off.y += Fq::one();
    for claim in [x_off, y_off] {
        let witness = prove(&vk, &proof, &fr(digest), Some(residue), Some(claim), None);
        assert_eq!(run(&vk, &witness.stack).error.as_deref(), Some(VERIFY_FAILS));
    }
}

/// The input must be below `r`: `input + r` gives the same `vk_x` but fails
/// the range check, and so does `r`. For the toy input, `input + r` is even
/// below `p`.
#[test]
fn input_must_be_canonical() {
    let (vk, proof, digest) = sp1();
    let [toy, _] = fixtures::toy();
    assert!(fr(toy.inputs[0]) + r() < p());
    for (key, proof, input) in [(&vk, &proof, fr(digest)), (&toy.vk, &toy.proof, fr(toy.inputs[0]))] {
        let witness = prove(key, proof, &(input + r()), None, None, None);
        assert!(witness.consistent);
        assert_eq!(
            failing_part(key, &witness.stack),
            Some("public input and comb table")
        );
    }
    let witness = prove(&vk, &proof, &r(), Some(honest_residue(&vk, &proof, &digest)), None, None);
    assert_eq!(failing_part(&vk, &witness.stack), Some("public input and comb table"));
}

/// `B` on the twist but outside G2 fails the check on its walk's endpoint,
/// before the final identity. Another point of G2 passes that check and fails
/// only the final identity.
#[test]
fn b_outside_g2_rejects() {
    let (vk, proof, digest) = sp1();
    let residue = honest_residue(&vk, &proof, &digest);
    let outside = (1u64..)
        .find_map(|k| {
            let point = G2Affine::get_point_from_x_unchecked(Fq2::new(Fq::from(k), Fq::one()), false)?;
            (!point.is_in_correct_subgroup_assuming_on_curve()).then_some(point)
        })
        .unwrap();
    let doubled = (proof.b + proof.b).into_affine();
    for (b, error) in [(outside, VERIFY_FAILS), (doubled, FINAL_IDENTITY_FAILS)] {
        let bad = Proof { b, ..proof.clone() };
        let witness = prove(&vk, &bad, &fr(digest), Some(residue), None, None);
        assert_eq!(run(&vk, &witness.stack).error.as_deref(), Some(error));
    }
}

/// The SP1 spend by part: the witness bytes of each kind of item, and the
/// execution varops of each labelled part of the script, measured by running
/// the script up to the end of every part.
#[test]
#[ignore = "runs the script once per part; prints the breakdown"]
fn breakdown() {
    let (vk, proof, digest) = sp1();
    let (script, parts) = labelled_script(&vk);
    let witness = witness(&vk, &proof, &digest);
    let kinds = item_kinds();
    assert_eq!(kinds.len(), witness.stack.len());
    let mut bytes: Vec<(&str, usize, usize)> = Vec::new();
    for (kind, item) in kinds.iter().zip(&witness.stack) {
        match bytes.iter_mut().find(|(label, _, _)| label == kind) {
            Some((_, count, total)) => (*count, *total) = (*count + 1, *total + item.len() + 1),
            None => bytes.push((kind, 1, item.len() + 1)),
        }
    }
    for (kind, count, total) in bytes {
        println!("witness\t{kind}\t{count}\t{total}");
    }

    let mut totals: Vec<(&str, u64)> = Vec::new();
    let mut before = 0;
    for part in &parts {
        let used = eval(&script[..part.end], &witness.stack, BUDGET).varops;
        match totals.iter_mut().find(|(label, _)| *label == part.label) {
            Some((_, total)) => *total += used - before,
            None => totals.push((part.label, used - before)),
        }
        before = used;
    }
    assert_eq!(before, eval(&script, &witness.stack, BUDGET).varops);
    for (label, varops) in totals {
        println!("varops\t{label}\t{varops}");
    }
}

/// Every listing in `schedules/` is the program the code builds now, and the
/// stack code the script runs for it computes it (`gsr schedule --verify`).
/// With `GROTH16_LISTINGS=1` the listings are written instead.
#[test]
fn schedules_are_current() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/schedules");
    let write = std::env::var("GROTH16_LISTINGS").as_deref() == Ok("1");
    let gsr = std::env::var("GSR").unwrap_or_else(|_| "gsr".into());
    for (name, text) in listings() {
        let path = format!("{dir}/{name}.txt");
        if write {
            std::fs::write(&path, &text).unwrap();
            continue;
        }
        let stale = format!("{name}: write the listings with GROTH16_LISTINGS=1, then run tools/schedule.py search {name}");
        assert_eq!(std::fs::read_to_string(&path).ok().as_deref(), Some(text.as_str()), "{stale}");
        let code = std::env::temp_dir().join(format!("groth16-{name}-{}.hex", std::process::id()));
        std::fs::write(&code, evalscript::hex(&scheduled(&name))).unwrap();
        let verify = std::process::Command::new(&gsr).args(["schedule", &path, "--verify"]).arg(&code).output();
        std::fs::remove_file(&code).unwrap();
        let verify = verify.expect("gsr: put it on the path or set GSR");
        assert!(verify.status.success(), "{stale}: {}", String::from_utf8_lossy(&verify.stderr));
    }
}


/// A false statement's witness with one change: the last two-step segment's
/// inverse chunk gets a third limb, and the last class hint's item holds the
/// next segment's inverses instead. If the script took the limb count from the
/// chunk's size, the third limb would be read as the last class. It is not
/// hashed, so it is chosen after the challenges, to satisfy the final identity.
/// The last group squares once, so the identity is quadratic in the class
/// value; bytes the reader skips, but the transcript hashes, give fresh
/// challenges until it has a root.
fn class_from_extra_limb(forged: &Witness) -> Vec<Vec<u8>> {
    let schedule = Schedule::new();
    let (nq, groups) = (quotient_chunks(schedule.quotient), schedule.groups);
    let inverses = |j: usize| nq + 6 + 2 * j;
    let classes = |j: usize| nq + 6 + 2 * j + 1;
    let k = groups - 1;
    assert_eq!(schedule.segment_lengths()[k], 2);
    let last = schedule.ops.iter().rposition(|op| *op == Op::GroupEnd).unwrap();
    assert_eq!(schedule.ops[last..].iter().filter(|op| **op == Op::Square).count(), 1);
    let p = p();
    let inverse = |a: &BigUint| a.modpow(&(&p - 2u32), &p);
    let at = |poly: &[BigUint], x: &BigUint| poly.iter().rev().fold(BigUint::zero(), |acc, c| (acc * x + c) % &p);
    let absorb = |state: &mut Vec<u8>, item: &[u8]| *state = Sha256::new().chain_update(item).chain_update(&*state).finalize().to_vec();
    let limbs = |values: &[BigUint]| -> Vec<u8> {
        values.iter().flat_map(|c| { let mut b = c.to_bytes_le(); b.resize(32, 0); b }).collect()
    };
    let next = &forged.stack[inverses(k + 1)];
    assert_eq!(next.len(), 96);
    for pad in 0u32.. {
        let mut stack = forged.stack.clone();
        let mut skipped = pad.to_le_bytes().to_vec();
        skipped.resize(32, 0);
        stack[classes(k)] = [&next[..64], &skipped, &next[64..]].concat();
        let mut state = Vec::new();
        for (entry, hashed) in stack[nq..].iter().zip(schedule.hashed()).rev() {
            if hashed {
                absorb(&mut state, entry);
            }
        }
        let rho = BigUint::from_bytes_le(&state) % &p;
        let mut total: Poly = Vec::new();
        for relation in &forged.relations {
            let odd = poly::twice_odd_part(relation);
            total.resize(total.len().max(odd.len()), BigUint::zero());
            for (i, c) in total.iter_mut().enumerate() {
                *c = (&*c * &rho + odd.get(i).cloned().unwrap_or_default()) % &p;
            }
        }
        let (quotient, _) = poly::div_p12(&total, 1);
        let mut coefficients: Vec<BigUint> = quotient.iter().step_by(2).cloned().collect();
        while coefficients.last().is_some_and(Zero::is_zero) {
            coefficients.pop();
        }
        coefficients.resize(schedule.quotient, BigUint::zero());
        let rev: Vec<BigUint> = coefficients.iter().rev().cloned().collect();
        let mut chunks = vec![limbs(&rev[..2])];
        chunks.extend(rev[2..].chunks_exact(6).map(limbs));
        stack.splice(..nq, chunks);
        for chunk in stack[..nq].iter().rev() {
            absorb(&mut state, chunk);
        }
        let z = BigUint::from_bytes_le(&state) % &p;
        let (mz, z2) = ((&p - &z) % &p, &z * &z % &p);
        let class: Vec<BigUint> = forged.stack[classes(k)].chunks(32).map(BigUint::from_bytes_le).collect();
        let g_true = at(&class, &z2);
        let diff = |j: usize| (at(&forged.relations[j], &z) + &p - at(&forged.relations[j], &mz)) % &p;
        // The groups before the last boundary, weighted as in the batched sum.
        let constant = (0..k).fold(BigUint::zero(), |acc, j| (acc * &rho + diff(j)) % &p) * &rho % &p * &rho % &p;
        // R_k(+-z) = P+-(G -+ z) and R_{k+1}(+-z) = (G +- z)^2 L+-.
        let (gm, gp) = ((&g_true + &p - &z) % &p, (&g_true + &z) % &p);
        let pp = at(&forged.relations[k], &z) * inverse(&gm) % &p;
        let pm = at(&forged.relations[k], &mz) * inverse(&gp) % &p;
        let lp = at(&forged.relations[k + 1], &z) * inverse(&(&gp * &gp % &p)) % &p;
        let lm = at(&forged.relations[k + 1], &mz) * inverse(&(&gm * &gm % &p)) % &p;
        let u = (z2.modpow(&BigUint::from(3u32), &p) + &p - 9u32) % &p;
        let rhs = &z * ((&u * &u + 1u32) % &p) % &p * at(&coefficients, &z2) % &p;
        // constant + rho (pp (G - z) - pm (G + z)) + lp (G + z)^2 - lm (G - z)^2 = rhs
        let a = (&lp + &p - &lm) % &p;
        let b = (&rho * ((&pp + &p - &pm) % &p) + 2u32 * &z % &p * ((&lp + &lm) % &p)) % &p;
        let c = (&constant + &p - &rho * &z % &p * ((&pp + &pm) % &p) % &p + &z2 * &a % &p + &p - &rhs) % &p;
        let disc = (&b * &b + &p * &p * 4u32 - 4u32 * &a % &p * &c % &p) % &p;
        let root = disc.modpow(&((&p + 1u32) >> 2), &p);
        if &root * &root % &p != disc {
            continue;
        }
        let g = (&p - &b + &root) % &p * inverse(&(2u32 * &a % &p)) % &p;
        // The reader repeats the 32-byte limb as all six class coefficients.
        let s = (0..6u32).fold(BigUint::zero(), |acc, i| (acc + z2.modpow(&BigUint::from(i), &p)) % &p);
        let mut limb = (g * inverse(&s) % &p).to_bytes_le();
        limb.resize(32, 0);
        stack[inverses(k)].extend(limb);
        return stack;
    }
    unreachable!()
}

#[test]
fn extra_step_inverse_limb_rejects() {
    let (vk, proof, digest) = sp1();
    let residue = honest_residue(&vk, &proof, &digest);
    let forged = prove(&vk, &proof, &fr(digest + Fr::one()), Some(residue), None, None);
    assert!(!forged.consistent);
    let stack = class_from_extra_limb(&forged);
    assert_eq!(failing_part(&vk, &stack), Some("step inverses"));
}
