import OMAReductions.R_mo_241958_R1
import Mathlib

/-!
# Step `mo-241958.R1.H4`: the `InP` / `¬InP` split of the dichotomy

`H4` of that reduction is the remaining dichotomy: any type family `F` that is in `P`, and whose language is
neither a bounded-exceptional language nor a `trianglesAndOne` language, is either in `P` or `NP`-complete.

The split is by **whether `factorLanguage F` is already in `P`**, which is the only case distinction a proof
of a dichotomy can make:

* `H1` — `InP (factorLanguage F)`: the left disjunct holds outright (`Or.inl`). No complexity theory needed.
* `H2` — `¬InP (factorLanguage F)`: the left disjunct is false, so the *whole* content of the dichotomy is
  the claim that the right disjunct holds — `NPComplete (factorLanguage F)`. Every hardness argument lives
  in this branch.

Together the two cases are exhaustive (`by_cases`), and the split makes the trivial half explicit rather than
burying it inside an `Or`-introduction, which is what a proof would do anyway.
-/

-- Reduction mo-241958.R1.H4.R1 of step mo-241958.R1.H4
-- Credit: @thread3d

namespace OMA.R_mo_241958_R1_H4_R1

open OMA.S_mo_241958

/-- The easy branch: the family is already in `P`. -/
def H1 : Prop :=
  ∀ F : TypeFamily, InP (typeLanguage F) →
    (∀ B, factorLanguage F ≠ factorLanguage (boundedExceptional B)) →
    (∀ t, 1 ≤ t → factorLanguage F ≠ factorLanguage (trianglesAndOne t)) →
    InP (factorLanguage F) →
      InP (factorLanguage F) ∨ NPComplete (factorLanguage F)

/-- The substantive branch: the family is not in `P`, so hardness must be proved. -/
def H2 : Prop :=
  ∀ F : TypeFamily, InP (typeLanguage F) →
    (∀ B, factorLanguage F ≠ factorLanguage (boundedExceptional B)) →
    (∀ t, 1 ≤ t → factorLanguage F ≠ factorLanguage (trianglesAndOne t)) →
    ¬ InP (factorLanguage F) →
      InP (factorLanguage F) ∨ NPComplete (factorLanguage F)

theorem main : H1 → H2 → OMA.R_mo_241958_R1.H4 := by
  intro h1 h2 F hF hB hT
  by_cases hin : InP (factorLanguage F)
  · exact h1 F hF hB hT hin
  · exact h2 F hF hB hT hin

end OMA.R_mo_241958_R1_H4_R1
