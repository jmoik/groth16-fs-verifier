#!/usr/bin/env bash
# Measure the SP1 spend: check the listings against the code and every
# schedule against its listing, export the script and witness, compress the script with `gsr compress`, trade bytes for unrolling charge with gsr_inline.py,
# fund it at its exact budget, run the static checks and attribute the
# committed bytes to the script's parts.
#
# usage: BITCOIN_UTIL=path/to/bitcoin-util [GSR=gsr] tools/measure.sh [OUT_DIR]
set -euo pipefail
cd "$(dirname "$0")/.."
out=${1:-out}
gsr=${GSR:-gsr}
: "${BITCOIN_UTIL:?set BITCOIN_UTIL to a bitcoin-util built from the gsr branch}"

GSR=$gsr cargo test --release --quiet schedules_are_current
GROTH16_EXPORT_DIR=$out cargo test --release --quiet sp1_proof_accepts
"$gsr" compress "$out/sp1.hex" -o "$out/sp1-compressed.hex" 2>/dev/null
python3 -I tools/gsr_fund_check.py "$BITCOIN_UTIL" "$out/sp1-request.json" "$out/sp1-compressed.hex" \
  > "$out/compressed.json"
read -r weight varops < <(python3 -I -c 'import json, sys
r = json.load(open(sys.argv[1])); print(r["weight_without_padding"], r["varops"])' "$out/compressed.json")
python3 -I tools/gsr_inline.py "$out/sp1-compressed.hex" "$out/sp1-committed.hex" \
  --weight "$weight" --varops "$varops" > /dev/null
python3 -I tools/gsr_fund_check.py "$BITCOIN_UTIL" "$out/sp1-request.json" "$out/sp1-committed.hex" \
  | tee "$out/funding.json"
"$gsr" check "$out/sp1-committed.hex"
cmp <("$gsr" unroll "$out/sp1-committed.hex" | tr -d '\n') <(tr -d '\n' < "$out/sp1.hex") \
  && echo "the committed script unrolls to the exported one"
"$gsr" attribute "$out/sp1-committed.hex" --plain "$out/sp1.hex" --labels "$out/sp1-parts.txt" \
  > "$out/attribute.json"
