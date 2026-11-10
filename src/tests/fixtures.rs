//! Proofs to test with: the SP1 proof in `fixtures/sp1.json` and arkworks
//! proofs of a toy circuit.

use ark_bn254::{Bn254, Fq, Fq2, Fr, G1Affine, G2Affine};
use ark_groth16::{prepare_verifying_key, Groth16, Proof, VerifyingKey};
use ark_relations::lc;
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError};
use ark_std::rand::{rngs::StdRng, SeedableRng};
use num_bigint::BigUint;
use serde_json::Value;

pub struct Statement {
    pub vk: VerifyingKey<Bn254>,
    pub proof: Proof<Bn254>,
    pub inputs: Vec<Fr>,
}

impl Statement {
    /// Whether arkworks' verifier accepts the proof.
    pub fn verifies(&self) -> bool {
        Groth16::<Bn254>::verify_proof(&prepare_verifying_key(&self.vk), &self.proof, &self.inputs).unwrap()
    }
}

fn number(value: &Value) -> BigUint {
    let hex = value.as_str().unwrap();
    let bytes: Vec<u8> = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect();
    BigUint::from_bytes_le(&bytes)
}

fn fq(value: &Value) -> Fq {
    Fq::from(number(value))
}

/// `G1Affine::new` and `G2Affine::new` check that the point is in its group.
fn g1(value: &Value) -> G1Affine {
    G1Affine::new(fq(&value[0]), fq(&value[1]))
}

fn g2(value: &Value) -> G2Affine {
    let fq2 = |i: usize| Fq2::new(fq(&value[i]), fq(&value[i + 1]));
    G2Affine::new(fq2(0), fq2(2))
}

/// The SP1 proof, with its two runtime inputs: the public-values digest and
/// the proof nonce.
pub fn sp1() -> Statement {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/fixtures/sp1.json");
    let data: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let (key, proof) = (&data["key"], &data["proof"]);
    let input = |index: usize| {
        let hex = data["public_inputs_be"][index].as_str().unwrap();
        Fr::from(BigUint::parse_bytes(hex.as_bytes(), 16).unwrap())
    };
    Statement {
        vk: VerifyingKey {
            alpha_g1: g1(&key["alpha"]),
            beta_g2: g2(&key["beta"]),
            gamma_g2: g2(&key["gamma"]),
            delta_g2: g2(&key["delta"]),
            gamma_abc_g1: key["ic"].as_array().unwrap().iter().map(g1).collect(),
        },
        proof: Proof {
            a: g1(&proof["a"]),
            b: g2(&proof["b"]),
            c: g1(&proof["c"]),
        },
        inputs: vec![input(1), input(4)],
    }
}

/// Knowledge of `a, b` with `a b = c` for the public `c`.
#[derive(Clone, Copy)]
struct Product {
    a: Option<Fr>,
    b: Option<Fr>,
}

impl ConstraintSynthesizer<Fr> for Product {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Result<(), SynthesisError> {
        let a = cs.new_witness_variable(|| self.a.ok_or(SynthesisError::AssignmentMissing))?;
        let b = cs.new_witness_variable(|| self.b.ok_or(SynthesisError::AssignmentMissing))?;
        let c = cs.new_input_variable(|| {
            Ok(self.a.ok_or(SynthesisError::AssignmentMissing)?
                * self.b.ok_or(SynthesisError::AssignmentMissing)?)
        })?;
        cs.enforce_constraint(lc!() + a, lc!() + b, lc!() + c)
    }
}

/// Two arkworks proofs of different statements under one key.
pub fn toy() -> [Statement; 2] {
    let mut rng = StdRng::seed_from_u64(0x4752_4f54_4831_3601);
    let setup = Product { a: None, b: None };
    let pk = Groth16::<Bn254>::generate_random_parameters_with_reduction(setup, &mut rng).unwrap();
    [(3u64, 4u64), (5, 9)].map(|(a, b)| {
        let (a, b) = (Fr::from(a), Fr::from(b));
        let circuit = Product {
            a: Some(a),
            b: Some(b),
        };
        Statement {
            vk: pk.vk.clone(),
            proof: Groth16::<Bn254>::create_random_proof_with_reduction(circuit, &pk, &mut rng).unwrap(),
            inputs: vec![a * b],
        }
    })
}
