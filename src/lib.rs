//! A BN254 Groth16 verifier in Bitcoin Script (Tapleaf 0xC2) that checks the
//! pairing equation by random evaluation. See the README for the argument and
//! its costs.
//!
//! - [`verifier_script`] compiles the script for a verifying key with one
//!   public input ([`fold_input`] fixes further inputs into `IC0`).
//! - [`witness`] produces the witness that spends it for a proof.

mod field;
mod opcodes;
mod poly;
mod program;
mod residue;
mod script;
mod witness;

pub use script::{labelled_script, listings, verifier_script, Part};
pub use witness::{fold_input, vk_x, witness, Witness};

#[cfg(test)]
mod tests;
