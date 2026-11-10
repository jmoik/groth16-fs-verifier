//! Runs a script on Bitcoin Core's Tapleaf 0xC2 interpreter through
//! `bitcoin-util evalscript` (set `BITCOIN_UTIL`).

use std::io::Write;
use std::process::{Command, Stdio};

use serde_json::{json, Value};

pub struct Eval {
    pub success: bool,
    pub error: Option<String>,
    pub varops: u64,
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

pub fn request(script: &[u8], stack: &[Vec<u8>], budget: u64) -> Value {
    json!({
        "protocol": 1,
        "sigversion": "tapleaf_0xc2",
        "script": hex(script),
        "stack": stack.iter().map(|item| hex(item)).collect::<Vec<_>>(),
        "varops_budget": budget,
    })
}

/// Execute `script` on `stack` (deepest item first) with a varops budget.
pub fn eval(script: &[u8], stack: &[Vec<u8>], budget: u64) -> Eval {
    let util = std::env::var_os("BITCOIN_UTIL")
        .expect("set BITCOIN_UTIL to a bitcoin-util built from the gsr branch (see README)");
    let mut child = Command::new(util)
        .arg("evalscript")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("bitcoin-util runs");
    let body = serde_json::to_vec(&request(script, stack, budget)).unwrap();
    child.stdin.take().unwrap().write_all(&body).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "bitcoin-util evalscript failed");
    let response: Value = serde_json::from_slice(&output.stdout).unwrap();
    Eval {
        success: response["success"].as_bool().unwrap(),
        error: response["error"].as_str().map(str::to_owned),
        varops: budget - response["varops-budget-remaining"].as_u64().unwrap(),
    }
}
