import OMAStatements.S_oeis_a301601
import Mathlib

/-!
# OEIS A301601 — reduction R1

We split the conjecture `35` is the largest integer not in the sequence into

* `H1`: the finite positive range `36 <= k <= 45` (explicit decompositions exist),
* `H2`: `35` itself is not representable (an exhaustive finite search),
* `H3`: every `k > 45` is a term (the genuinely infinite part of the problem).

Verified data (exhaustive meet-in-the-middle search over multisets of `11` sixth powers
with all parts below `k`): `35` has no representation, while `36, ..., 45` do, e.g.
`36^6 = 19^6+19^6+19^6+30^6+33^6+1^6+1^6+1^6+7^6+14^6+14^6` and
`45^6 = 21^6+25^6+26^6+33^6+43^6+1^6+4^6+7^6+7^6+13^6+19^6`.
-/

open OMA.S_oeis_a301601

namespace OMA.R_oeis_a301601_R1

/-- Every `k` with `35 < k <= 45` is a term (explicit witnesses exist for each of them). -/
def H1 : Prop := ∀ k : ℕ, 35 < k → k ≤ 45 → IsTerm k

/-- `35` is not a term (a finite, exhaustive verification). -/
def H2 : Prop := ¬ IsTerm 35

/-- Every `k` strictly larger than the verified finite range is a term. -/
def H3 : Prop := ∀ k : ℕ, 45 < k → IsTerm k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a301601.main := by
  intro h1 h2 h3
  refine ⟨h2, ?_⟩
  intro k hk
  by_cases h : k ≤ 45
  · exact h1 k hk h
  · exact h3 k (by omega)

end OMA.R_oeis_a301601_R1
