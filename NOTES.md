# Notes: Groth16 in Bitcoin Script

What this verifier taught us about proof systems in Script. The numbers are the SP1 spend in the
[README](README.md).

The main lesson: in Script, checking a result costs far less than computing it. Checking every Fp12 product as one
polynomial identity at a hashed random point takes the spend from 59,896 WU (the earlier direct verifier) to 22,099 WU,
at a 2⁻²⁴⁶ soundness error.

## Cost model

A spend pays for its bytes or its execution, whichever is larger, so a verifier has to shrink both.

$$
\text{funded weight} = \max\left(W,\ \left\lceil \frac{V + 500{,}000}{10{,}000} \right\rceil\right)
$$

- **W** is the weight: script and witness bytes at 1 WU each.
- **V** is varops, the execution budget (BIP 440). It is charged per operation by operand size and calibrated to
  run time, so it doubles as a run-time benchmark.
- When V binds, the spender buys budget by padding the witness with an item the script drops.
  `tools/measure.sh` finds the smallest padding that funds the spend.
- The size of the padding shows which side binds. Here the bytes weigh 22,082 WU, and 220,487,629 varops need
  22,099 WU, so a 16-byte padding item suffices: bytes and execution are balanced.

## Verify, don't compute

Script charges heavily for computation and little for reading witness data. So any expensive result that the
prover can supply and the script can check cheaply becomes a hint:

- **Inverses:** one hinted h = 1/(n₀n₁n₂n₃) per walk step, checked with one product (h·n₀n₁n₂n₃ = 1). It is
  shared by the three G2 walks and the comb round for `vk_x`.
- **Final exponentiation:** replaced by a residue witness c with c^λ = f·s, s in Fp6 (Novakovic and Eagen,
  ePrint 2024/640).
- **Fp12 products:** replaced by random evaluation (next section).

The trade pays only where computing costs far more than reading data: Script, SNARK circuits, Cairo (Garaga
verifies pairings on Starknet the same way). A native CPU verifier gains nothing, because Fp12 multiplication is
fast there and no prover is around to supply hints.

## Random evaluation replaces Fp12 multiplication

The script never multiplies in Fp12. It checks all claimed products as one polynomial identity at a random point.

Fp12 elements are polynomials in w of degree below 12 over the 254-bit field Fp, multiplied modulo
P12(w) = w¹² − 18w⁶ + 82. They are field elements, not curve points.

1. The Miller loop is cut into 36 groups. At each of the 35 boundaries, the prover writes the running value into
   the witness (6 coefficients, see below). It also writes the 78 coefficients of one batched quotient Q.
2. The script hashes the witness, item by item, into a SHA-256 chain. The challenge ρ comes from everything but
   Q, and the point z from everything.
3. The script evaluates every factor at z. The value of a product at z is the product of the values, so each
   Fp12 product becomes one Fp product.
4. It checks Σ ρ^(35−j)·(Eⱼ(z) − Eⱼ(−z)) = z·P12(z)·Q(z²). This says that each group's product, reduced
   modulo P12, lands on the next boundary's class.

Why each piece is there:

- **The quotient Q:** evaluation at z respects multiplication but not reduction modulo P12. Q turns
  "A mod P12 = target" into the exact identity A = target + P12·Q.
- **Groups:** squaring at every Miller step would make the unreduced degree explode. Boundary hints reset it.
- **Classes modulo Fp6:** Fp6 factors vanish in the final exponentiation, so a hint needs 6 coefficients instead
  of 12. Evaluating at z and −z isolates the odd part being checked.
- **The witness hash is the commitment:** the polynomials have only hundreds of coefficients (288 witness items),
  so they sit in the witness whole. A STARK has millions and needs a Merkle commitment instead.

No polynomial is ever multiplied in Script. What remains is Fp arithmetic, Horner's rule for Q(z²), Fp2
arithmetic for the G2 walks, and the SHA-256 transcript.

## Soundness: one point is enough in a 254-bit field

A false claim passes with probability about 2⁻²⁴⁶ per attempt, so one evaluation point suffices for BN254. It
would not for a 32-bit field.

- **Schwartz–Zippel:** checking A(z) = B(z) is checking D(z) = 0 for D = A − B. A nonzero D of degree d has at
  most d roots, so a random z exposes a false claim unless it hits one of them.
- **Here:** at most about 170 roots for z and 35 for ρ, out of p ≈ 2²⁵⁴. That gives about 2⁻²⁴⁶.
- **Order matters:** z is drawn after every coefficient is fixed. Changing any coefficient changes the hash and
  gives an unrelated z, so grinding needs about 2²⁴⁶ attempts.
- **More points buy nothing:** BN254 itself offers about 100 bits. The one added assumption is SHA-256 as a random
  oracle.
- **Small fields (BabyBear, M31, about 2³¹):** one base-field point gives about 205 / 2³¹ ≈ 2⁻²³, which can be ground
  in seconds. The fix is to keep the 31-bit coefficients but draw z from a degree-4 extension (about 2¹²⁴
  elements), for an error of about 2⁻¹¹⁶. A coefficient times a power of z then costs 4 base multiplications,
  and an extension product 9 to 16. RISC Zero and Stwo draw their challenges this way.
- **Several base-field points instead:** k points give (2⁻²³)ᵏ, so about 6 points for 128 bits. That costs more
  than the extension.

## The other techniques

The README's [How the size is reached](README.md#how-the-size-is-reached) lists all ten techniques, each with
the funded weight without it. Three of them are worth remembering beyond this verifier:

- **G2 membership for free:** the Miller loop already walks B to [6x+2]B + ψ(B) − ψ²(B). Checking that this
  equals −ψ³(B) enforces φ(B) = O with φ = [6x+2] + ψ − ψ² + ψ³, which only G2 points satisfy. The check costs a
  few products instead of an estimated 6,000 WU for a separate subgroup test.
- **A comb that shares the step inverse:** `vk_x` is computed in 88 affine rounds, one per walk step, so each
  round's denominator rides on the step's hinted inverse.
- **Lazy reduction:** Script numbers are arbitrary-precision integers, so a whole sum of products is formed
  unreduced and reduced once. Reducing every product and sum instead funds at 29,508 WU.

## Pitfalls, naming and open questions

- **Lazy subtraction breaks zero checks:** x + kp − y is never 0 as an integer, even when x ≡ y mod p, so a
  nonzero check on it accepts equal inputs. Reduce before comparing. Here every comparison is made after
  reduction modulo p.
- **Naming:** call the two verifiers *direct* and *random-evaluation*, not *deterministic*. Both are
  deterministic programs. The difference is an exact check versus one with a 2⁻²⁴⁶ error under SHA-256 as a
  random oracle.
- **Native field opcodes beat random evaluation and drop its one extra assumption:** with the draft
  field-register opcodes (branch `field-register`), the direct verifier funds at 14,604 WU with 136.5M execution
  varops. Random evaluation with today's GSR opcodes needs 22,099 WU and 189.1M. The field-register witness is
  10 items, 906 bytes, with no Fiat–Shamir assumption.
- **Open:** does a dedicated polynomial-multiplication opcode add anything beyond field registers? It would
  barely help the random-evaluation verifier, which multiplies no polynomials.
- **Second implementation:** the same techniques, applied to RISC Zero's Groth16 receipt in a separate Python
  implementation, reach 21,111 WU.

## Sources

- Jens Groth, *On the Size of Pairing-based Non-interactive Arguments*, 2016.
- Andrija Novakovic and Liam Eagen, *On Proving Pairings*, ePrint 2024/640 (residue witness).
- [README](README.md) of this repository, for every measured number above.
