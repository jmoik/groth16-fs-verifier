# Groth16 verification in Bitcoin Script with GSR

A proof of concept: one Taproot spend verifies a BN254 Groth16 proof in Bitcoin Script, using the Great Script
Restoration (GSR) for Tapleaf 0xC2 (BIP 440 varops, BIP 441 restored opcodes, and the reusable-macros draft).
The spend that verifies an SP1 6.0.1 proof weighs **22,099 WU**, 0.55% of a block. A direct port of a
conventional verifier weighs 285,655 WU for the same proof; the ten techniques in
[How the size is reached](#how-the-size-is-reached) close the gap. [NOTES.md](NOTES.md) collects what the work
taught about proof systems in Script.

This is research code. GSR is a proposal and is not active. The code has had two independent automated reviews
(LLM agents), but no human audit. See [Soundness notes](#soundness-notes) for what a deployment would still need.

## What the script checks

The script is compiled for one verifying key with one public input. It accepts a witness only if all of the
following hold:

1. The public input is below r.
2. A and C are on E(Fp) (G1 has cofactor 1). B is on the twist E'(Fp2) and in G2.
3. The claimed `vk_x` equals `IC0 + input·IC1`, computed in the script.
4. `e(A, B) = e(α, β) · e(vk_x, γ) · e(C, δ)`.

Item 4 is checked with no Fp12 arithmetic. The Miller loop is checked as polynomial identities at one random
point, and the final exponentiation is replaced by a residue witness. Everything else is exact integer
arithmetic in the script.

Statements with more inputs are verified by fixing the extra inputs into `IC0` (`fold_input`). SP1's wrapper has
five public inputs: three are constants of the deployment and one is the proof nonce, which this proof sets to
zero. That leaves the public-values digest as the only runtime input.

## Assumptions

- **Unchanged from any Groth16 verifier:**
  - Groth16's knowledge soundness on BN254, at about 100-bit security.
  - The trusted setup of the key.
  - The correctness of the circuit (here, SP1's recursion and wrapper circuits).
- **Added by this verifier:** SHA256 is modelled as a random oracle (Fiat–Shamir). The statistical error is
  about 2^-246 per attempt, and a spender who tries 2^k witnesses gets 2^(k−246). This is the only added
  assumption. Every other trick below is exact.
- **Consensus:** the size depends on the GSR pricing at the tested revision and on the reusable-macros draft
  ([Reproduce](#reproduce)).

## How the size is reached

| Trick | Assumption it adds | Funded weight without it |
| --- | --- | ---: |
| [Random evaluation instead of Fp12 arithmetic](#1-random-evaluation-instead-of-fp12-arithmetic) | SHA256 as a random oracle | 59,896 WU (measured) |
| [Classes modulo Fp6](#2-classes-modulo-fp6) | none | about 31,000 WU (estimate) |
| [One batched quotient](#3-one-batched-quotient) | none | about 88,000 WU (estimate) |
| [Residue witness instead of final exponentiation](#4-residue-witness-instead-of-final-exponentiation) | none | about 42,000 WU (estimate) |
| [Affine walks with one checked inverse per step](#5-affine-walks-with-one-checked-inverse-per-step) | none | about 32,000 WU (measured on an earlier version) |
| [`vk_x` by a comb that shares the step inverse](#6-vk_x-by-a-comb-that-shares-the-step-inverse) | none | about 23,800 WU (measured on an earlier version) |
| [G2 membership from B's walk](#7-g2-membership-from-bs-walk) | none | about 28,000 WU (estimate) |
| [Lazy reduction](#8-lazy-reduction) | none | 29,508 WU (measured) |
| [One public input](#9-one-public-input) | none; accepts only nonce 0 | 23,428 WU (measured) |
| [Macro compression](#10-macro-compression) | the reusable-macros draft | 474,046 WU (measured) |

"Measured" means a funded spend on Bitcoin Core's interpreter. "Measured on an earlier version" is the step's
measured gain in the version history, applied to today's weight. Estimates are explained in each section. The
gains do not simply add up.

The tricks are not independent. Tricks 2 and 3 only exist within trick 1. With trick 1 removed, the cheapest
known form is the direct verifier, which keeps tricks 4, 8 and 10 and uses its own forms of 5 to 7.

### 1. Random evaluation instead of Fp12 arithmetic

Fp12 = Fp6[w]/(w² − v) = Fp[w]/P12 with P12(w) = w¹² − 18w⁶ + 82, and u = w⁶ − 9. The Miller loop is cut into
36 groups. At each of the 35 boundaries the spender supplies the current value (as a class, trick 2). Each
group's claim is a polynomial identity in w: the previous value, run through the group's squarings, lines and
residue factors, equals the next value modulo P12.

All claims are batched with a challenge ρ (trick 3). The script checks the batched identity at one point z.
Every product it computes is then a base-field product. Evaluating a line at z and multiplying it into the
running values at z and −z takes six.

ρ and z come from a SHA256 chain over the witness, item by item: ρ from everything except the quotient Q, and z
from everything. The key is not hashed, because the script commits to it.

A false claim passes only if ρ or z is a root of a nonzero polynomial. That is at most 35 roots for ρ and about
170 for z, out of p ≈ 2^254. The probability is about 2^-246 per attempt.

- **If removed:** compute in Fp12 exactly, which is a direct verifier. The SHA256 random-oracle
  assumption goes away. The earlier direct verifier (lazy reduction, projective walks, residue witness,
  comb `vk_x`) funds this proof at 59,896 WU with two inputs. Affine walks would lower that, but this was not
  measured.

### 2. Classes modulo Fp6

A factor in Fp6* does not change the pairing check. The final exponentiation sends it to 1, because
p⁶ − 1 divides (p¹² − 1)/r. Every class of Fp12*/Fp6* has exactly one representative g(w²) + w, so a boundary
hint is the six coefficients of g, not twelve.

A product A lies in the class of g′ + w exactly when A·(g′ − w) has no odd part modulo P12. So the script only
needs the odd part, and it gets it by tracking the running product at z and at −z: A(z) − A(−z) = 2·odd(z).

- **If removed:** hint exact Fp12 values. That costs 6 more items per boundary (+210 items), and a quotient for
  the full identity instead of its odd part (about +78 items). That is about +9,500 bytes, partly offset by
  dropping the −z product (about −1,000 WU of execution): about 31,000 WU. No assumption changes.

### 3. One batched quotient

The 36 group relations E_j share one quotient:
Σ ρ^(35−j)·(E_j(w) − E_j(−w)) = w·Q(w²)·P12(w). Q has 78 coefficients. The script folds each group into an
accumulator, `acc ← ρ·acc + E_j(z) − E_j(−z)`, and compares `acc` with z·P12(z)·Q(z²) at the end.

- **If removed:** each relation needs its own quotient. The cheapest unbatched schedule (computed from the same
  degree bounds) takes about 2,300 witness items instead of 288, about +66,000 bytes. No assumption changes;
  ρ's 35/p share of the error disappears.

### 4. Residue witness instead of final exponentiation

The spender supplies c with c^λ = f·s, where λ = 6x + 2 − p² + p + p³ is a multiple of r and s is a 27th root
of unity in Fp6 (Novakovic and Eagen, ePrint 2024/640). Then f^((p¹² − 1)/r) = 1 follows exactly.

The loop runs on f·c^(−λ). It starts from the class of c^(−1) and multiplies by c^(−d) at every nonzero
digit d, so the squarings build c^(−(6x+2)) alongside f. The tail multiplies by the classes of c^(−p), c^(p²),
c^(−p³) and of e(α, β)'s Miller value. The Frobenius classes are derived from c's six coefficients with fixed
constants. s lies in Fp6, so it drops out with trick 2.

- **If removed:** compute the final exponentiation. Its hard part is about 190 Fp12 squarings with exact
  intermediate values, so about 50 more groups of exact hints. Roughly +20,000 WU (estimate). No assumption
  changes.

### 5. Affine walks with one checked inverse per step

The three G2 walks (γ at `vk_x`, δ at C, B at −A) are affine. Each step needs one Fp2 inverse per walk. The
spender supplies one number h = 1/(n₀n₁n₂n₃): the product of the three walks' denominator norms and the comb
round's denominator (trick 6). The script checks h·n₀n₁n₂n₃ = 1 and derives each inverse with a few products.
A wrong hint or a zero denominator fails.

The γ and δ walks run in the script instead of being precomputed. Precomputing them would cost about 23,000
committed bytes of line constants (176 lines × 4 × 33 B) to save about 8,000 WU of execution (estimate).

- **If removed:** projective walks. In the version history this step took the spend from 36,010 to 25,974 WU
  (toy proof, two inputs): about +10,000 WU. No assumption changes.

### 6. `vk_x` by a comb that shares the step inverse

The 254-bit input is split into three 88-bit rows. One column of the rows selects one of eight table entries
(subset sums of IC1, 2^88·IC1, 2^176·IC1). That gives 88 affine rounds T ← 2T + E, computed as (T + E) + T with
one inversion. There is one round per walk step, so each round's denominator rides on the step's hinted
inverse. The table index is computed in the script from one packed number: mask, then reduce modulo 2^89 − 2.

The comb starts at a fixed point S = [s]·G, with s the bytes of a fixed string. Every entry carries the offset
H = (IC0 − 2^88·S)/(2^88 − 1), so the last round lands exactly on `vk_x`. The spender claims `vk_x` up front,
because the γ lines need it from the first step. The script compares the claim with the comb's result at the
end.

- **If removed:** the earlier comb (complete projective formulas, its own rounds). In the version history this
  step took the spend from 25,171 to 23,427 WU (toy proof, two inputs): about +1,700 WU. No assumption changes.
  The affine rounds have exceptional cases. Hitting one needs a known relation between S and the IC points (a
  discrete logarithm), and the spend would fail closed, not open.

### 7. G2 membership from B's walk

The Miller loop walks B to [6x + 2]B + ψ(B) − ψ²(B). The script checks that this endpoint equals −ψ³(B), which
enforces φ(B) = O with φ = [6x + 2] + ψ − ψ² + ψ³. On E'(Fp2), ψ² = tψ − p, so φ = a + bψ with
a = 6x + 2 + p − tp and b = 1 − t + t² − p. deg φ is a multiple of r and prime to the cofactor 2p − r, and r does
not divide 2p − r. So only points of G2 pass. The check costs a few products.

- **If removed:** B must still be checked. A separate test ψ(B) = [6x²]B needs about 127 more affine steps on
  one point: roughly +6,000 WU (estimate). No assumption changes.

### 8. Lazy reduction

Script numbers are arbitrary-precision integers, so each sum of products (for example a whole Fp2 product or a
line coefficient) is formed unreduced and reduced once with `<p> OP_MOD`. A value used once is passed on
unreduced. Script numbers are unsigned and `OP_SUB` fails on underflow, so a sum with negative terms starts
from a multiple of p at least as large as everything it subtracts. Values are moved, not copied, on their last
use. The compiler is `src/program.rs`.

- **If removed:** reducing every product and every sum funds at 29,508 WU (measured). No assumption changes.

### 9. One public input

SP1 6.0.1's Groth16 wrapper has five public inputs: program key, public-values digest, exit code, vk root and
proof nonce. Three are constants of the deployment and are folded into `IC0`. This proof's nonce is zero, so
its term vanishes, and the script takes the digest alone. With one input, the comb needs exactly as many rounds
as the loop has walk steps, and its table is half the size.

- **If removed:** keep the nonce as a second runtime input: 23,428 WU (measured). Folding changes no
  assumption. It narrows what is accepted to proofs with nonce 0.

### 10. Macro compression

The inline script is 460,791 bytes. Tapleaf 0xC2's `OP_MACRO`/`OP_CALLMACRO` (reusable-macros draft) let the
committed script declare repeated sequences once. Unrolling them costs 300 varops per substituted instruction.
`gsr compress` minimizes the committed bytes. `tools/gsr_inline.py` then inlines declarations while that lowers
the funded weight, so bytes and varops meet: committed 8,831 bytes. `gsr unroll` reproduces the inline script
byte for byte.

- **If removed:** commit the inline script: 474,046 WU (measured), above the 400,000 WU limit for standard
  transactions. No cryptographic assumption is involved, but the verifier depends on the macros draft.

## Where the bytes go

A spend is funded when its varops fit in weight × 10,000 − 500,000. This spend needs 220,487,629 varops:
189,108,985 to execute and 31,378,644 to unroll macros. Its bytes alone weigh 22,082 WU, so a 16-byte padding
item brings it to 22,099 WU. Bytes and varops are balanced: saving either alone gains little.

| Part of the transaction | WU |
| --- | ---: |
| Transaction without witness (one input, one 34-byte output script) | 376 |
| Committed script (8,831 bytes, with length prefix) | 8,834 |
| Verifier witness (393 items, with length prefixes) | 12,833 |
| Padding item | 17 |
| Control block (33 bytes), item count, segwit marker | 39 |
| **Total** | **22,099** |

The script by part. Committed bytes are `gsr attribute`'s split of the 8,831 committed bytes. Execution varops
are measured by running the script up to the end of each part.

| Part | Runs | Inline bytes | Committed bytes | Execution varops |
| --- | ---: | ---: | ---: | ---: |
| Transcript (SHA256 chain over the 393 items) | 1 | 1,968 | 109 | 4,089,500 |
| Challenges ρ, z, Q(z²) | 1 | 3,050 | 101 | 1,267,902 |
| Public input range check, comb table | 1 | 676 | 676 | 54,854 |
| Curve checks | 1 | 767 | 486 | 246,441 |
| Setup (powers of z, residue tail, walk blocks) | 1 | 4,996 | 2,115 | 1,532,944 |
| Tangent steps (3 walks) | 65 | 233,415 | 1,331 | 94,515,525 |
| Chord steps (3 walks) | 23 | 80,496 | 1,228 | 32,960,307 |
| Step inverses | 88 | 47,238 | 389 | 21,644,440 |
| `vk_x` comb rounds | 88 | 66,775 | 726 | 23,554,968 |
| Squarings of the running product | 65 | 4,810 | 414 | 1,760,200 |
| Residue factors | 21 | 1,638 | 336 | 632,604 |
| Group boundaries | 35 | 10,325 | 211 | 5,634,489 |
| ψ of the walk bases | 2 | 3,630 | 340 | 953,934 |
| Tail factors | 1 | 78 | 16 | 30,124 |
| Final checks | 1 | 928 | 353 | 230,753 |
| `OP_DROP` of the padding item | 1 | 1 | 1 | |
| **Total** | | **460,791** | **8,831** | **189,108,985** |

The witness:

| Item | Count | Bytes |
| --- | ---: | ---: |
| Group classes g (6 per boundary) | 210 | 6,926 |
| Step inverses h | 88 | 2,901 |
| Quotient Q | 78 | 2,445 |
| Residue witness's class | 6 | 198 |
| Proof A, B, C | 8 | 264 |
| Claimed `vk_x` | 2 | 66 |
| Public input | 1 | 33 |
| **Total** | **393** | **12,833** |

## Soundness notes

- **Fiat–Shamir.** Every witness item enters the transcript as its own SHA256 step, so item boundaries are
  unambiguous. ρ is taken before Q, and z after Q.
- **Hinted inverses are checked, not trusted.** h·(product) = 1 modulo p proves that every denominator is
  nonzero and fixes every derived inverse.
- **Hints need not be canonical.** All arithmetic is exact over the integers and reduced modulo p before any
  comparison, and `OP_SUB` fails on underflow. An oversized hint either computes the same values modulo p or
  fails. The public input is range-checked below r.
- **P12 is irreducible** (ξ = 9 + u is neither a square nor a cube in Fp2), so no class, line or tail factor
  is zero.
- **Completeness.** The affine formulas have no branch for exceptional cases, so such a spend fails. Walks of
  points of order r have none. For the comb, see trick 6.
- **Points at infinity cannot be spent.** A, C and `vk_x` are affine. A valid proof with A or C at infinity
  fails closed; honest randomized proofs do not hit this.
- **The witness is not bound to the transaction.** The script has no signature or introspection check, so
  anyone who sees a spend can reuse its witness in another transaction. With the SP1 key, any valid proof for
  any digest spends. A deployment must tie the digest, and through it the payout, to the spending transaction.
- **The witness is malleable.** Items need not be minimally encoded, so a third party can re-encode one and
  recompute ρ, Q and z. This changes the wtxid and weight, not what is proven.
- **Tests** (`src/tests/mod.rs`, all on Bitcoin Core's interpreter):
  - The SP1 proof and two arkworks proofs are accepted, the latter by one byte-identical script.
  - Flipping any one witness item is rejected.
  - False statements fail the final identity.
  - A claimed `vk_x` that does not match the input fails, even though every pairing relation holds for it.
  - The input plus r fails the range check.
  - B outside G2 fails the endpoint check, and B in G2 but wrong fails the final identity.
  - A key with another folded nonce rejects the proof.

## Code

| File | Contents |
| --- | --- |
| `src/script.rs` | The verifier script: walk steps, inverses, comb, group boundaries, setup, final checks, schedule |
| `src/witness.rs` | The spender's side: walks, comb, hints, quotient, transcript |
| `src/program.rs` | Straight-line programs over Fp and their compiler to Script (lazy reduction) |
| `src/poly.rs` | Fp12 as Fp[w]/P12, classes modulo Fp6 |
| `src/residue.rs` | The residue witness |
| `src/field.rs` | BN254 constants and conversions from arkworks |
| `src/tests/` | End-to-end tests, the evaluator harness, fixtures |
| `fixtures/sp1.json` | The SP1 6.0.1 proof and its key, with the constant inputs folded |
| `tools/` | Funding check, macro inlining, measurement script |

The prover side uses arkworks for curve and pairing arithmetic. The script never depends on the proof:
`verifier_script(vk)` is a function of the key alone.

## Reproduce

Requirements:

- Rust (tested with 1.91).
- `bitcoin-util` from [bitcoin-gsr/bitcoin](https://github.com/bitcoin-gsr/bitcoin), branch `gsr` at
  `de567461d0`, which adds the `evalscript` command
  (`cmake -B build -DBUILD_UTIL=ON && cmake --build build --target bitcoin-util`).
- `gsr` from [bitcoin-gsr/gsr-tooling](https://github.com/bitcoin-gsr/gsr-tooling) at `6bafd3b`.

```bash
export BITCOIN_UTIL=/path/to/bitcoin/build/bin/bitcoin-util
cargo test --release                                            # all tests (about 20 s)
tools/measure.sh out                                            # funded weight, checks, attribution
cargo test --release breakdown -- --ignored --nocapture         # witness bytes and varops by part
```

`tools/measure.sh` prints the funding report: funded weight, the exact budget accepted, and one byte less
rejected. It also runs `gsr check` and checks that the committed script unrolls to the inline one. It writes
the attribution to `out/attribute.json`. The weight assumes one input, one output with a 34-byte script and a
33-byte control block.

## Earlier versions

| Verifier | Funded weight (SP1) |
| --- | ---: |
| Direct port of a conventional verifier | 285,655 WU |
| Direct, optimized (lazy reduction, comb `vk_x`, residue witness) | 59,896 WU |
| Random evaluation, two public inputs | 23,428 WU |
| **Random evaluation, one public input** | **22,099 WU** |

The earlier versions were measured the same way but are not part of this repository.

Branch `field-register` verifies the same proof without Fiat–Shamir in 14,604 WU, using draft field-register
opcodes that go beyond GSR.
