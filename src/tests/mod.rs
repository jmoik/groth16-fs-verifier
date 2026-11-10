//! End-to-end tests on Bitcoin Core's interpreter. Every test that runs a
//! script needs `BITCOIN_UTIL` (see the README).

mod evalscript;
mod fixtures;

use ark_bn254::{Bn254, Fq, Fq12, Fq2, Fr, G2Affine};
use ark_ec::pairing::Pairing;
use ark_ec::CurveGroup;
use ark_ff::{One, Zero};
use ark_groth16::{Proof, VerifyingKey};

use self::evalscript::{eval, Eval};
use crate::field::{fr, r};
use crate::opcodes::OP_DROP;
use crate::residue::residue_witness;
use crate::script::{Op, Schedule};
use crate::witness::prove;
use crate::{fold_input, labelled_script, verifier_script, vk_x, witness};

const BUDGET: u64 = 1_000_000_000;
const FINAL_IDENTITY_FAILS: &str =
    "Script evaluated without error but finished with a false/empty top stack element";
const VERIFY_FAILS: &str = "Script failed an OP_VERIFY operation";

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
    for statement in [&first, &second] {
        let witness = witness(&statement.vk, &statement.proof, &statement.inputs[0]);
        assert!(witness.consistent);
        let result = run(&statement.vk, &witness.stack);
        assert!(result.success, "{:?}", result.error);
    }
    accepts("toy", &first.vk, &first.proof, &first.inputs[0]);
}

/// A false statement has no residue witness. The spender's best attempt, the
/// residue witness of the true statement, fails the final identity.
#[test]
fn false_statement_rejects() {
    let (vk, proof, digest) = sp1();
    let residue = honest_residue(&vk, &proof, &digest);
    for wrong in [digest + Fr::one(), Fr::zero()] {
        let f = Bn254::multi_miller_loop(
            [-proof.a, vk.alpha_g1, vk_x(&vk, &fr(wrong)), proof.c],
            [proof.b, vk.beta_g2, vk.gamma_g2, vk.delta_g2],
        );
        assert!(residue_witness(&f.0).is_none());
        let witness = prove(&vk, &proof, &fr(wrong), Some(residue), None);
        assert!(!witness.consistent);
        assert_eq!(
            run(&vk, &witness.stack).error.as_deref(),
            Some(FINAL_IDENTITY_FAILS)
        );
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
        let witness = prove(&vk, &proof, &fr(wrong), None, Some(claimed));
        assert!(witness.consistent, "the pairing relations hold for the claim");
        assert_eq!(run(&vk, &witness.stack).error.as_deref(), Some(VERIFY_FAILS));
    }
}

/// The input must be below `r`: `digest + r` gives the same `vk_x` but fails
/// the range check.
#[test]
fn input_must_be_canonical() {
    let (vk, proof, digest) = sp1();
    let witness = prove(&vk, &proof, &(fr(digest) + r()), None, None);
    assert!(witness.consistent);
    assert_eq!(run(&vk, &witness.stack).error.as_deref(), Some(VERIFY_FAILS));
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
        let witness = prove(&vk, &bad, &fr(digest), Some(residue), None);
        assert_eq!(run(&vk, &witness.stack).error.as_deref(), Some(error));
    }
}

/// A script for a key with the nonce folded in accepts only that nonce.
#[test]
fn folded_input_is_fixed() {
    let statement = fixtures::sp1();
    let [digest, nonce] = statement.inputs[..] else {
        unreachable!()
    };
    let other = fold_input(&statement.vk, &(nonce + Fr::one()));
    let witness = witness(&fold_input(&statement.vk, &nonce), &statement.proof, &digest);
    assert!(witness.consistent);
    assert!(!run(&other, &witness.stack).success);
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
    let schedule = Schedule::new();

    let mut kinds = vec!["quotient Q"; schedule.quotient];
    kinds.extend(["residue class"; 6]);
    kinds.extend(["proof A, B, C"; 8]);
    kinds.push("public input");
    kinds.extend(["claimed vk_x"; 2]);
    for op in &schedule.ops {
        match op {
            Op::Double | Op::Add(_) | Op::PostAdd(_) => kinds.push("step inverses"),
            Op::GroupEnd => kinds.extend(["group classes"; 6]),
            _ => {}
        }
    }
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
