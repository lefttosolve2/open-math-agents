import OMAStatements.S_oeis_a136863
import Mathlib

/-!
Reduction of oeis-a136863: split the digit-restricted square set equality into
the two inclusions.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a136863_R2

open OMA.S_oeis_a136863

def H1 : Prop :=
  {k : ℕ | UsesDigits k ∧ UsesDigits (k ^ 2) ∧ ¬ 10 ∣ k} ⊆ ({1, 1071} : Set ℕ)

def H2 : Prop :=
  ({1, 1071} : Set ℕ) ⊆ {k : ℕ | UsesDigits k ∧ UsesDigits (k ^ 2) ∧ ¬ 10 ∣ k}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a136863.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a136863_R2
