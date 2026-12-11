import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1
import Mathlib

/-!
# Step `Erdos828…lehmer_conjecture.R1.H2.R1`: split off the prime `n = 2`

`H2` of that reduction is the **prime** direction of the totient statement (the companion to round 685, which handled the
converse direction `φ(n) ∣ n - 1 → Prime n`):

    ∀ n : ℕ, 1 < n → Prime n → Nat.totient n ∣ n - 1

For a prime `n` we have `φ(n) = n - 1`, so the divisibility holds trivially — the content of this statement is therefore not
arithmetic but the totient identity. The split is by `n = 2` versus `n ≠ 2`:

* `H1` — `n = 2`: the smallest prime above 1. Here `φ(2) = 1` and `2 - 1 = 1`, so the claim is the concrete `1 ∣ 1` —
  a single instance where both sides of the totient identity are literally `1`.
* `H2` — `n ≠ 2`, so `n` is an odd prime: the general range, where `φ(n) = n - 1` requires the characterisation of totients of
  primes and the divisibility is `(n - 1) ∣ (n - 1)`.

`n = 2` is the unique even prime and also the only prime at which `n - 1 = 1`, so it is the degenerate end of the totient
identity rather than a representative case. Both branches are nonempty (`n = 2` and `n = 3`).

**Pair structure (rounds 685 and 695).** Round 685 reduced the direction "`1 < n` and `φ(n) ∣ n - 1` imply `Prime n`" with
boundary `n = 2`; this reduces the direction "`1 < n` and `Prime n` imply `φ(n) ∣ n - 1`" with the same boundary. Both
directions' admissible sets have least element `2` — they are **not** complementary classes here but dual implications over
the *same* domain, so the boundaries coincide rather than being adjacent. That is a third distinct pair pattern, alongside
the parity pairs (adjacent boundaries, rounds 689/692, 690/693) and the squarefree pair (non-adjacent, rounds 687/694).

**Rules checked before writing:** parent declares
`namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1`; no `open` line needed (`Nat.totient` and `Prime` fully
qualified); both branches nonempty (round 506/620); decidable axis, no witness (round 509); no existential constant
(round 582/594); no `let` (round 486).

**Verbatim copy** of `1 < n → Prime n → Nat.totient n ∣ n - 1` (rounds 668–669), including the `ℕ`-truncated subtraction
`s - 1`; at `n = 2` the truncation is harmless, and `1 < n` rules out the degenerate cases.

**`ℕ∞`/`omega` caveat:** not applicable — all comparisons are on `ℕ` with `omega`-friendly arithmetic.
-/

-- Reduction Erdos828.erdos_828.variants.lehmer_conjecture.R1.H2.R1 of step
-- Erdos828.erdos_828.variants.lehmer_conjecture.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H2_R1

/-- The prime `n = 2`, where `φ(2) = 1 = 2 - 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Prime n → n = 2 → Nat.totient n ∣ n - 1

/-- The odd primes `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Prime n → n ≠ 2 → Nat.totient n ∣ n - 1

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1.H2 := by
  intro h1 h2 n hn hp
  by_cases h : n = 2
  · exact h1 n hn hp h
  · exact h2 n hn hp h

end OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H2_R1
