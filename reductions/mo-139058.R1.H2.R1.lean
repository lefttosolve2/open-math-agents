import OMAReductions.R_mo_139058_R1
import Mathlib

/-!
# Step `mo-139058.R1.H2`: split the open core by distance

`H2` of that reduction is the open core of "does the operation on pairs of primes always repeat?" — for prime
pairs `p ≠ q` whose distance is neither `1`, `2` nor `4`, show the orbit of `f` repeats.

The conclusion is existential (`∃ i j, i < j ∧ f^[i] x = f^[j] x`), so it does **not** split on its own.
What splits is the hypothesis: the excluded distances are `{1,2,4}`, so the open core consists of the pairs at
distance exactly `3` together with those at distance at least `5`. Those two families are separated by a
decidable arithmetic condition, and the split is the one the reduction's own header makes ("the pairs at
distance `3` or at least `5`"):

* `H1` — distance exactly `3`: prime pairs `(p, p+3)` (or `(p+3, p)`). The difference `q - p = 3` is odd, so
  the residue class `A(p,q)` modulo `3` has different structure from the even-distance families; and twin /
  cousin prime pairs are already excluded, so this is a genuinely separate sub-family.
* `H2` — distance at least `5`.

Each hypothesis carries its case as an extra assumption, so both are *easier* than R1's `H2`; `main` supplies
the case by `by_cases` on whether the distance is exactly `3`, which is decidable.
-/

-- Reduction mo-139058.R1.H2.R1 of step mo-139058.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_139058_R1_H2_R1

open OMA.S_mo_139058

/-- The distance-`3` family. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ¬ (q = p + 1 ∨ q = p + 2 ∨ q = p + 4 ∨ p = q + 1 ∨ p = q + 2 ∨ p = q + 4) →
    (q = p + 3 ∨ p = q + 3) →
    ∃ i j : ℕ, i < j ∧ f^[i] (p, q) = f^[j] (p, q)

/-- The family at distance at least `5`. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ¬ (q = p + 1 ∨ q = p + 2 ∨ q = p + 4 ∨ p = q + 1 ∨ p = q + 2 ∨ p = q + 4) →
    ¬ (q = p + 3 ∨ p = q + 3) →
    ∃ i j : ℕ, i < j ∧ f^[i] (p, q) = f^[j] (p, q)

theorem main : H1 → H2 → OMA.R_mo_139058_R1.H2 := by
  intro h1 h2 p q hp hq hne hex
  by_cases h3 : q = p + 3 ∨ p = q + 3
  · exact h1 p q hp hq hne hex h3
  · exact h2 p q hp hq hne hex h3

end OMA.R_mo_139058_R1_H2_R1
