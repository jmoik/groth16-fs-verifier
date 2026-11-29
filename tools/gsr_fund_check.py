#!/usr/bin/env python3
"""Fund a Tapleaf 0xC2 script with the smallest padding item and check it at the exact
weight-derived budget (weight * 10,000 - 500,000), and, when the padding is not empty, at one
byte less.

usage: gsr_fund_check.py BITCOIN_UTIL REQUEST.json SCRIPT.hex

REQUEST.json is the evalscript request the tests export (`sp1-request.json`); its stack, without
its last (padding) item, is the verifier witness. SCRIPT.hex starts with the OP_DROP that removes
the padding item. The weight assumes one input, one output with a 34-byte script and a 33-byte
control block.
"""
import argparse, json, subprocess

ap = argparse.ArgumentParser()
ap.add_argument("util")
ap.add_argument("request")
ap.add_argument("script")
a = ap.parse_args()
stack = json.load(open(a.request))["stack"][:-1]
script = open(a.script).read().strip()


def cs(n):
    return 1 if n < 253 else 3 if n <= 0xFFFF else 5 if n <= 0xFFFFFFFF else 9


def weight(items_hex):
    items = [len(x) // 2 for x in items_hex]
    s = len(script) // 2
    witness = cs(len(items) + 2) + sum(cs(n) + n for n in items) + cs(s) + s + cs(33) + 33 + 2
    base = 4 + 1 + (36 + 1 + 4) + 1 + (8 + 1 + 34) + 4
    return base * 4 + witness


def evaluate(items_hex, budget):
    request = {"protocol": 1, "sigversion": "tapleaf_0xc2", "script": script,
               "stack": items_hex, "varops_budget": budget}
    out = subprocess.run([a.util, "evalscript"], input=json.dumps(request),
                         capture_output=True, text=True, check=True).stdout
    r = json.loads(out)
    return r["success"], r["error"], budget - r["varops-budget-remaining"]


def budget(w):
    return w * 10_000 - 500_000


ok, err, varops = evaluate(stack + ["00"], 4_000_000_000)
assert ok, err
pad = 0
while budget(weight(stack + ["00" * pad])) < varops:
    pad += 1
w = weight(stack + ["00" * pad])
funded = stack + ["00" * pad]
ok_exact, err_exact, used = evaluate(funded, budget(w))
report = {"committed_script_bytes": len(script) // 2, "weight_without_padding": weight(stack),
          "varops": varops, "padding_bytes": pad, "funded_weight": w, "budget": budget(w),
          "exact_ok": ok_exact, "exact_varops": used}
if pad:
    shorter = stack + ["00" * (pad - 1)]
    ok_less, err_less, _ = evaluate(shorter, budget(weight(shorter)))
    report |= {"one_byte_less_ok": ok_less, "one_byte_less_error": err_less}
print(json.dumps(report, indent=1))
