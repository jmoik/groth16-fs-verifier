# Groth16 verification in Bitcoin Script with GSR

A proof of concept: one Taproot spend verifies a BN254 Groth16 proof in Bitcoin Script, using the Great Script
Restoration (GSR) for Tapleaf 0xC2 (BIP 440 varops, BIP 441 restored opcodes, and the reusable-macros draft).
The spend that verifies an SP1 6.0.1 proof weighs **16,720 WU**, 0.42% of a block. A direct port of a
conventional verifier weighs 285,655 WU for the same proof, with the nonce as a second runtime input
([Earlier versions](#earlier-versions)). The ten techniques in [How the size is reached](#how-the-size-is-reached)
close the gap. [NOTES.md](NOTES.md) collects what the work taught about proof systems in Script.

This is research code. GSR is a proposal and is not active. The code has had independent automated reviews (LLM
agents, see [Review](#review)), but no human audit. See [Soundness notes](#soundness-notes) for what a deployment would still need.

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
| [Random evaluation instead of Fp12 arithmetic](#1-random-evaluation-instead-of-fp12-arithmetic) | SHA256 as a random oracle | 59,896 WU (measured, two inputs) |
| [Classes modulo Fp6](#2-classes-modulo-fp6) | none | about 28,000 WU (estimate) |
| [One batched quotient](#3-one-batched-quotient) | none | about 82,000 WU (estimate) |
| [Residue witness instead of final exponentiation](#4-residue-witness-instead-of-final-exponentiation) | none | about 38,000 WU (estimate) |
| [Affine walks with one checked inverse per step](#5-affine-walks-with-one-checked-inverse-per-step) | none | about 28,000 WU (estimate) |
| [`vk_x` by a comb that shares the step inverse](#6-vk_x-by-a-comb-that-shares-the-step-inverse) | none | about 20,000 WU (estimate) |
| [G2 membership from B's walk](#7-g2-membership-from-bs-walk) | none | about 24,000 WU (estimate) |
| [Lazy reduction](#8-lazy-reduction) | none | about 24,400 WU (measured) |
| [One public input](#9-one-public-input) | none; accepts only nonce 0 | about 18,100 WU (estimate) |
| [Macro compression](#10-macro-compression) | the reusable-macros draft | 341,136 WU (measured) |

"Measured" means a funded spend of this proof on Bitcoin Core's interpreter, with one runtime input unless the
row says two. An earlier version of this verifier funds at 23,428 WU with two inputs and 22,099 WU with one.
Estimates are explained in each section. The gains do not simply add up. The figures for tricks 2 to 8 were
measured or estimated on the 18,333 WU version, with five comb rows and stack code from our own compiler.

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

ρ and z come from a SHA256 chain over the witness, item by item (h ← SHA256(item ‖ h)): ρ from everything except
the quotient Q, and z from everything. The step inverses (trick 5) and the claimed `vk_x` (trick 6) are left out, because the hashed
items fix them modulo p. The key is not hashed, because the script commits to it.

A false claim passes only if ρ or z is a root of a nonzero polynomial. That is at most 35 roots for ρ and 159 for
z, out of p ≈ 2^254. The probability is about 2^-246 per attempt.

- **If removed:** compute in Fp12 exactly, which is a direct verifier. The SHA256 random-oracle
  assumption goes away. The earlier direct verifier (lazy reduction, projective walks, γ and δ lines as script
  constants, residue witness, comb `vk_x`) funds this proof at 59,896 WU with two inputs, against 23,428 WU for
  an earlier version of this verifier with two inputs. Affine walks would lower that, but this was not
  measured.

### 2. Classes modulo Fp6

A factor in Fp6* does not change the pairing check. The final exponentiation sends it to 1, because
p⁶ − 1 divides (p¹² − 1)/r. Every class of Fp12*/Fp6* other than Fp6* itself has exactly one representative
g(w²) + w, so a boundary hint is the six coefficients of g, not twelve, sent as one 192-byte item that the
script splits. An honest running value lands in Fp6*
with negligible probability, and would only stop the spend.

A product A lies in the class of g′ + w exactly when A·(g′ − w) has no odd part modulo P12. So the script only
needs the odd part, and it gets it by tracking the running product at z and at −z: A(z) − A(−z) = 2·odd(z).

- **If removed:** hint exact Fp12 values. That costs 6 more coefficients per boundary (+6,720 bytes), and a
  quotient for the full identity instead of its odd part (about +78 items, +2,600 bytes). That is about +9,300
  bytes. The spend is then bound by its bytes, so dropping the −z product (about −1,000 WU of execution) does not
  lower it: about 28,000 WU. No assumption changes.

### 3. One batched quotient

The 36 group relations E_j share one quotient:
Σ ρ^(35−j)·(E_j(w) − E_j(−w)) = w·Q(w²)·P12(w). Q has 74 coefficients: in every factor, the terms of the other
parity than its degree lie at least 9 degrees below the top, so an even-degree relation has an odd part 9 degrees
shorter. The script folds each group into an accumulator, `acc ← ρ·acc + E_j(z) − E_j(−z)`, and compares `acc`
with z·P12(z)·Q(z²) at the end.

- **If removed:** each relation needs its own quotient. The cheapest unbatched schedule (computed from the same
  degree bounds) has a group per step: 30 more boundaries and about 1,760 more coefficients, about +64,000
  bytes. No assumption changes; ρ's 35/p share
  of the error disappears.

### 4. Residue witness instead of final exponentiation

The spender supplies c with c^λ = f·s, where λ = 6x + 2 − p² + p + p³ is a multiple of r and s is a 27th root
of unity in Fp6 (Novakovic and Eagen, ePrint 2024/640). Then f^((p¹² − 1)/r) = 1 follows exactly.

The loop runs on f·c^(−λ). It starts from the class of c^(−1) and multiplies by c^(−d) at every nonzero
digit d, so the squarings build c^(−(6x+2)) alongside f. The tail multiplies by the classes of c^(−p), c^(p²),
c^(−p³) and of e(α, β)'s Miller value. The Frobenius classes are derived from c's six coefficients with fixed
constants; the class of c^(p³) is that of c^(p²) mapped once more, since the p² constants lie in Fp. s lies in Fp6, so it drops out with trick 2.

- **If removed:** compute the final exponentiation. Its hard part is about 190 Fp12 squarings with exact
  intermediate values, so about 50 more groups of exact hints. Roughly +20,000 WU (estimate). No assumption
  changes.

### 5. Affine walks with one checked inverse per step

The three G2 walks (γ at `vk_x`, δ at C, B at −A) are affine. Each step needs one Fp2 inverse per walk. The
spender supplies one number h per step: h = 1/(2n₀n₁n₂n₃), with the three walks' denominator norms and the comb
round's denominator (trick 6), in the 64 tangent steps, and h = 1/(n₀n₁n₂) in the 23 chord steps. The script
checks 2h·n₀n₁n₂n₃ = 1 or h·n₀n₁n₂ = 1 and derives each inverse with a few products; in a tangent step, 3h·n₃
carries the slope's constant 3/2. A wrong hint or a zero denominator fails. The hints of the steps between two
group boundaries travel as one item of two or three 32-byte limbs, a number the schedule fixes.

The loop runs over 6x + 2 in signed binary with its top digits written 1, 1 instead of the NAF's 1, 0, −1: 64
tangent steps instead of 65, with the same 21 nonzero digits.

The walks' read-only items (P's coordinates at z and Q) stay in place: each step's program reads them at fixed
depths, and only the current points move. Q is stored with its x-coordinate negated, so a chord's x_T − x_Q is a
sum. A chord's line also passes through ±Q, so its constant is l·x_Q ∓ y_Q and its odd part at z is
l₀K₀ + l₁K₁ ∓ Y_Q, where K₀, K₁ and Y_Q are computed once per base point (and again after each ψ). The γ and δ
walks run in the script instead of being precomputed. Precomputing them would cost about 23,000
committed bytes of line constants (176 lines × 4 × 33 B) to save about 8,000 WU of execution (estimate).

- **If removed:** projective walks. In the version history this step took the spend from 36,010 to 25,974 WU
  (toy proof, two inputs, before the macro inlining of trick 10): about +10,000 WU (estimate). No assumption
  changes.

### 6. `vk_x` by a comb that shares the step inverse

The 254-bit input is split into four 64-bit rows. One column of the rows selects one of 16 table entries: a
subset sum of the bases 2^(64i)·IC1 plus an offset H = −(sum of the bases)/2. With that offset, entry 15 − d is
the negative of entry d, so only 8 entries are stored and a round negates y for the upper half. That gives 64
affine rounds T ← 2T + E, computed as (T + E) + T with one inversion, one in each tangent step, so each round's
denominator rides on the step's hinted inverse. The table index is computed in the script from one packed
number M, one row every 65 bits, which waits on the altstack and is doubled each round: mask the rows' top bits,
shift, then reduce modulo 2^65 − 2. Four rows, the fewest that fit in the 64 tangent steps, weigh less than
five (17,719 against 18,261 WU, measured on an earlier version): the smaller table saves more committed bytes than
the extra rounds cost.

The comb starts at S with 2^64·S + (2^64 − 1)·H = IC0, so the last round lands exactly on `vk_x`. The spender
claims `vk_x` up front, because the γ lines need it from the first step. The script compares the claim with the
comb's result at the end.

- **If removed:** the earlier comb (complete projective formulas, its own rounds). In the version history this
  step took the spend from 25,171 to 23,427 WU (toy proof, two inputs; the affine comb then had 127 rounds over
  a 16-entry table, 39 of them before the loop with hints of their own): about +1,700 WU (estimate). No assumption changes.
  The affine rounds have exceptional cases. Every point of the comb is a combination of IC0 and IC1 with a
  nonzero IC0 part, and every entry a multiple of IC1, so hitting one needs a known relation between IC0 and IC1
  (a discrete logarithm), and the spend would fail closed, not open.

### 7. G2 membership from B's walk

The Miller loop walks B to [6x + 2]B + ψ(B) − ψ²(B). The script checks that this endpoint has the x-coordinate
of ψ³(B). Then it is either −ψ³(B), which enforces φ(B) = O with φ = [6x + 2] + ψ − ψ² + ψ³, or ψ³(B), which
enforces φ′(B) = O with φ′ = [6x + 2] + ψ − ψ² − ψ³. On E'(Fp2), ψ² = tψ − p, so φ = a + bψ with
a = 6x + 2 + p − tp and b = 1 − t + t² − p, and deg(a + bψ) = a² + tab + pb². deg φ is a multiple of r and prime
to the cofactor 2p − r, and r does not divide 2p − r, so φ(B) = O only for B in G2. deg φ′ is prime to
#E'(Fp2) = r(2p − r), so φ′(B) = O only for B = O, which is not affine. The check costs a few products.

- **If removed:** B must still be checked. A separate test ψ(B) = [6x²]B needs about 127 more affine steps on
  one point: roughly +6,000 WU (estimate). No assumption changes.

### 8. Lazy reduction

Script numbers are arbitrary-precision integers, so each sum of products (for example a whole Fp2 product or a
line coefficient) is formed unreduced and reduced once with `<p> OP_MOD`. A value used once is passed on
unreduced. Script numbers are unsigned and `OP_SUB` fails on underflow, so `src/program.rs` tracks a lower and
an upper bound for every value. A sum whose positive terms are at least its negative terms needs nothing more.
Otherwise it starts from a multiple of p: the smallest that suffices of p, 2p and the largest multiples below
2^510 and 2^766, so the script needs only four such constants. Some values carry such a multiple so that their
consumers need none: each walk's yP, z³, the stored comb entries and the imaginary limb of each line's
constant c0. The running product's reduction is deferred: a squaring, a residue factor and the second walk's
line product are left unreduced for the next product, which reduces. A value below its declared lower bound can only make an `OP_SUB` fail. A factor common to all coefficients
is applied once, after the sum. Each program's operations are written out for `gsr schedule`; see
[Stack code](#stack-code).

- **If removed:** reducing every product and every sum funds at about 24,400 WU (measured; this variant is not in
  the repository, and independent implementations of the description differ by about 10 WU). That is `src/program.rs`
  with `<p> OP_MOD` after every `OP_MUL` by a value or a constant, every sum of two or more terms reduced even
  when used once, and no lower bounds, so every subtraction takes a bias sized for reduced values. A copy and a
  sum of one product are not reduced again. No assumption changes.

### 9. One public input

SP1 6.0.1's Groth16 wrapper has five public inputs: program key, public-values digest, exit code, vk root and
proof nonce. Three are constants of the deployment and are folded into `IC0`. This proof's nonce is zero, so
its term vanishes, and the script takes the digest alone. A second input would need rows of its own in the comb
(trick 6).

- **If removed:** keep the nonce as a second runtime input. Its rows need at least a second table of 8 stored
  entries, about 550 committed bytes, and the spend is balanced, so it grows by at least that: about 18,100 WU or more
  (estimate). Folding changes no assumption.
  It narrows what is accepted to proofs with nonce 0.

### 10. Macro compression

The inline script is 306,592 bytes. Tapleaf 0xC2's `OP_MACRO`/`OP_CALLMACRO` (reusable-macros draft) let the
committed script declare repeated sequences once. Unrolling costs 300 varops per substituted instruction and
per macro reference, plus writing the unrolled script.
`gsr compress` minimizes the committed bytes. `tools/gsr_inline.py` then inlines declarations while that lowers
the funded weight, so bytes and varops meet: committed 3,797 bytes, from 3,723 out of `gsr compress`. `gsr unroll` reproduces the inline script
byte for byte.

- **If removed:** commit the inline script: 319,517 WU (measured), 19 times the weight and close to the
  400,000 WU limit for standard transactions. No cryptographic assumption is involved, but the verifier depends
  on the macros draft.

## Where the bytes go

A spend is funded when its varops fit in weight × 10,000 − 500,000. This spend needs 166,697,356 varops:
141,593,812 to execute (300 of them to drop the padding item) and 25,103,544 to unroll macros. That needs
16,720 WU; the bytes weigh 16,719 WU without the padding item, so the padding item is empty and its length byte
brings the spend to 16,720 WU. Bytes and varops are balanced: saving either alone gains almost nothing.

| Part of the transaction | WU |
| --- | ---: |
| Transaction without witness (one input, one 34-byte output script) | 376 |
| Committed script (3,797 bytes, with length prefix) | 3,800 |
| Verifier witness (90 items, with length prefixes) | 12,506 |
| Padding item (empty) | 1 |
| Control block (33 bytes), item count, segwit marker | 37 |
| **Total** | **16,720** |

The script by part. Committed bytes are `gsr attribute`'s split of the 3,797 committed bytes, rounded to whole
bytes so that they add up to the total (largest remainders round up). Execution varops
are measured by running the script up to the end of each part.

| Part | Runs | Inline bytes | Committed bytes | Execution varops |
| --- | ---: | ---: | ---: | ---: |
| Transcript (SHA256 chain over 52 of the 90 items) | 1 | 287 | 67 | 919,523 |
| Challenges ρ, z, Q(z²) and unpacking the proof | 1 | 1,745 | 116 | 1,484,780 |
| Curve checks | 1 | 804 | 106 | 269,556 |
| Public input range check, comb table | 1 | 724 | 687 | 100,373 |
| Setup (residue tail, walk items, chord constants) | 1 | 6,012 | 1,191 | 2,029,359 |
| Tangent steps (3 walks) | 64 | 158,208 | 508 | 73,423,296 |
| Chord steps (3 walks) | 23 | 54,005 | 396 | 21,601,344 |
| Step inverses | 87 | 37,672 | 209 | 18,816,140 |
| `vk_x` comb rounds | 64 | 31,424 | 69 | 14,458,572 |
| Squarings of the running product | 64 | 384 | 1 | 841,984 |
| Residue factors | 21 | 210 | 0 | 340,200 |
| Group boundaries | 35 | 10,215 | 133 | 5,800,609 |
| ψ of the walk bases | 2 | 4,386 | 217 | 1,338,322 |
| Tail factors | 1 | 78 | 12 | 30,124 |
| Final checks | 1 | 437 | 84 | 139,330 |
| `OP_DROP` of the padding item | 1 | 1 | 1 | 300 |
| **Total** | | **306,592** | **3,797** | **141,593,812** |

The witness:

| Item | Count | Bytes |
| --- | ---: | ---: |
| Group classes g (one item of six limbs per boundary) | 35 | 6,755 |
| Step inverses h (one item of two or three limbs per segment) | 36 | 2,820 |
| Quotient Q (one item of two limbs, then items of six) | 13 | 2,381 |
| Residue witness's class (one item of six limbs) | 1 | 193 |
| Proof B and A (one item of six limbs), C (one of two) | 2 | 258 |
| Claimed `vk_x` | 2 | 66 |
| Public input | 1 | 33 |
| **Total** | **90** | **12,506** |

## Soundness notes

- **Fiat–Shamir.** Every hashed witness item enters the transcript as its own SHA256 step, so item boundaries
  are unambiguous. ρ is taken before Q, and z after Q. The step inverses and the claimed `vk_x` are not hashed:
  the check of h against the denominator norms fixes each h modulo p from hashed items, and the comparison with
  the comb fixes `vk_x`. Any other choice of them computes the same values modulo p, or fails. This needs every
  item to play only the role its position gives it: the script reads a fixed number of 32-byte limbs from each
  packed item, set by the schedule. Reading as many limbs as an item's size allows would let a spender put an
  unhashed limb where the next class is read, and choose it after the challenges.
- **Hinted inverses are checked, not trusted.** h·(product) = 1 modulo p proves that every denominator is
  nonzero and fixes every derived inverse.
- **Hints need not be canonical.** All arithmetic is exact over the integers and reduced modulo p before any
  comparison, and `OP_SUB` fails on underflow. An oversized hint either computes the same values modulo p or
  fails; a class item is split into six 32-byte numbers. The public input is range-checked below r.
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
  - False statements fail the final identity: other inputs, and the proof under a key with another nonce
    folded in.
  - A false statement whose last boundary class is chosen so that the last two relations cancel without the
    weights ρ^j fails the final identity.
  - A, B or C off its curve fails the curve checks, including B off the twist in one limb only.
  - The script's ρ and z equal the transcript as specified here.
  - A wrong step inverse fails its check.
  - A step-inverse item with one limb more than its segment has steps fails its check. A script that took the
    limb count from the item's size would read that limb, chosen after the challenges, as the next class, and
    accept a false statement built that way (found in review of the 16,727 WU version).
  - A claimed `vk_x` off in either coordinate fails.
  - A claimed `vk_x` that does not match the input fails, even though every pairing relation holds for it.
  - The input plus r, and r itself, fail the range check.
  - B outside G2 fails the endpoint check, and B in G2 but wrong fails the final identity.

## Review

Each version goes to two independent automated reviewers (LLM agents) that get the code and no conclusions. One
checks correctness: that the script enforces what this README claims, that every rejection fails at the check it
is meant to hit, that the measurements are right, and that comparisons use equal shapes. The other looks for fewer
bytes, opcodes and lines. Confirmed findings are fixed and the review repeats until both come back clean. The
changes from 17,543 to 16,720 WU had one correctness pass over the whole code and no minimalism pass. These
findings were declined:

- **No padding item** (0 WU for this spend, measured in review: without the item and its `OP_DROP` the varops
  bind):
  the leading `OP_DROP` and an empty item let the same pipeline fund any key, whichever side binds.
- **A test that drops one limb of the G2 endpoint check**: it needs a point outside G2 whose endpoint matches
  in one limb, which nobody can construct.
- **A line evaluated without its constant c0** (−48 WU, measured on an earlier version): the line then needs an unreduced degree-15
  form, which grows Q from 74 to 110 coefficients and raises the root bound for z.
- **Trimming NOTES.md**: it repeats some README numbers, but it is the write-up of what the work taught.
- **Other quotient schedules** (32 boundaries and 97 coefficients: 18,397 against 18,333 WU, measured on the five-row version): they weigh
  more, and schedules with fewer groups raise the root bound for z.
- **Squaring the running products inside the first tangent step** (−21 WU, measured in review of the 18,333
  WU version): within noise.
- **Scaling each line by 1/yP with one more hint** (−6 WU, measured in review of the 18,333 WU version): about 60
  changed lines.
- **Ranking stack code by the compressed script**: the search ranks a window by its own cost, and code that is
  cheaper alone can compress worse. The residue and tail factors' searched code saves 46 varops per run but funded
  at 17,722 WU against 17,719 (measured on an earlier version), so their plain code stays. Searching with
  `gsr compress` in the loop: not tried.
- **The curve checks before the comb data** (−5 WU, measured in review of the 17,719 WU version): within noise.
- **Stack code as hex instead of `.asm` text** (about −50 lines, estimate), and **listings without names**
  (about −30 lines, estimate): the text is what a reviewer reads.
- **`OP_EQUALVERIFY … OP_1` at the end of the final checks** (−1 WU, measured in review): within noise, and it
  changes the failure the tests check.
- **Routing the comb point, `M` and `acc` through the chord's inverse program** instead of four `OP_SWAP
  OP_TOALTSTACK` per chord step (about −5 to −10 WU, estimate): not tried.
- **Dropping `Witness::consistent`** (about 11 lines): the tests use it to show that a false statement's
  witness is inconsistent before the script rejects it.
- **Setup outputs computed in their final order** (at most 150 inline bytes and 16 WU, once, estimate): not
  tried.
- **Earlier versions re-measured in today's shape**: their code is not in this repository. Each comparison
  states its shape instead.

## Code

| File | Contents |
| --- | --- |
| `src/script.rs` | The verifier script: walk steps, inverses, comb, group boundaries, setup, final checks, schedule |
| `src/witness.rs` | The spender's side: walks, comb, hints, quotient, transcript |
| `src/program.rs` | Straight-line programs over Fp (lazy reduction), written out as listings |
| `schedules/` | Each program's listing (`.txt`) and the stack code found for it (`.asm`) |
| `src/poly.rs` | Fp12 as Fp[w]/P12, classes modulo Fp6 |
| `src/residue.rs` | The residue witness |
| `src/field.rs` | BN254 constants and conversions from arkworks |
| `src/tests/` | End-to-end tests, the evaluator harness, fixtures |
| `fixtures/sp1.json` | The SP1 6.0.1 proof and its key, with the constant inputs folded |
| `tools/` | Stack code search, funding check, macro inlining, measurement script |

### Stack code

The script runs 27 straight-line programs, from the curve checks to the walk steps. Each is a listing for
`gsr schedule` in `schedules/<name>.txt`, with the multiples of p that keep subtractions non-negative written in.
The script takes each program's stack code from `schedules/<name>.asm`.

- `cargo test` fails when a listing differs from the program the code builds, or when the stack code the script
  runs does not compute it: `gsr schedule --verify` runs the code on the named inputs as terms.
  `GROTH16_LISTINGS=1 cargo test schedules_are_current` writes the listings anew.
- `tools/schedule.py search NAME ...` improves the stack code with `gsr schedule`, one window between two fixed
  stacks at a time, by varops plus bytes weighted by how often the program runs. Programs that compute the same
  share code, so that it compresses: the three pairs of a step, the end of a chord and a tangent step, and the two
  chord signs. Its docstring has the details.

The prover side uses arkworks for curve and pairing arithmetic. The script never depends on the proof:
`verifier_script(vk)` is a function of the key alone.

## Reproduce

Requirements:

- Rust (tested with 1.91).
- `bitcoin-util` from [bitcoin-gsr/bitcoin](https://github.com/bitcoin-gsr/bitcoin), branch `gsr` at
  `de567461d0`, which adds the `evalscript` command
  (`cmake -B build -DBUILD_UTIL=ON && cmake --build build --target bitcoin-util`).
- `gsr` from [bitcoin-gsr/gsr-tooling](https://github.com/bitcoin-gsr/gsr-tooling) at `3270914`, and Python 3.
  `tools/schedule.py` searches with `gsr schedule --cost varops`.

```bash
export BITCOIN_UTIL=/path/to/bitcoin/build/bin/bitcoin-util
export GSR=/path/to/gsr-tooling/target/release/gsr              # or gsr on the path
cargo test --release                                            # all tests (about 20 s)
tools/measure.sh out                                            # funded weight, checks, attribution
cargo test --release breakdown -- --ignored --nocapture         # witness bytes and varops by part
```

`tools/measure.sh` prints the funding report: funded weight, the exact budget accepted and, when the padding
item is not empty, one byte less rejected. It also runs `gsr check` and checks that the committed script unrolls to the inline one. It writes
the attribution to `out/attribute.json`. The weight assumes one input, one output with a 34-byte script and a
33-byte control block.

## Earlier versions

| Verifier | Runtime inputs | Funded weight (SP1) |
| --- | ---: | ---: |
| Direct port of a conventional verifier | 2 | 285,655 WU |
| Direct, optimized (lazy reduction, comb `vk_x`, residue witness) | 2 | 59,896 WU |
| Random evaluation | 2 | 23,428 WU |
| Random evaluation | 1 | 22,099 WU |
| Random evaluation, after review | 1 | 18,333 WU |
| Random evaluation, stack code from `gsr schedule`, four comb rows | 1 | 17,543 WU |
| **Random evaluation, 64-step loop, packed witness items, shared chord constants** | **1** | **16,720 WU** |

All fund the same proof the same way (same envelope, same Core revision); 22,099 WU is commit `abf8891` of this
repository. Beyond the inputs, the direct verifiers differ in four ways:

- The direct verifiers precompute the γ and δ lines instead of walking γ and δ: the port carries them in a
  34,176-byte hash-committed witness item, the optimized one as 23,232 bytes of script constants.
- The direct port computes `vk_x` from a witnessed GLV trace, whose cost depends on the input's value: it funds
  the toy proof at 260,100 WU. The optimized direct verifier uses a projective comb without shared inverses.
- The direct verifiers test G2 membership with a separate subgroup check instead of reading it off B's walk.
- The direct port encodes its macros with an earlier selection instead of `gsr compress`.

The code of the direct verifiers is not part of this repository. The earlier random-evaluation versions hash
every witness item, the step inverses and `vk_x` included; they use a quotient of 78 coefficients and an older
comb (with one input, three 88-bit rows over an 8-entry table; with two, 127 rounds over a 16-entry table, 39 of
them before the loop with hints of their own).

Branch `field-register` verifies the same proof without Fiat–Shamir in 14,604 WU, using draft field-register
opcodes that go beyond GSR, measured with `bitcoin-util` from `de567461d0` plus the draft's commits (a local
branch). Their charges in that draft are placeholders. From loop step 48 on, it replaces the
γ and δ walks by line constants (6,744 bytes).
