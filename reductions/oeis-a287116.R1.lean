import OMAStatements.S_oeis_a287116
import Mathlib

/-!
Reduction of oeis-a287116: split the exceptional nonsquare non-repdigit set
equality into the two inclusions.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a287116_R1

open OMA.S_oeis_a287116

def H1 : Prop :=
  ({n : ℕ | 0 < n ∧ ¬ IsSquare n ∧ ¬ Rep n} : Set ℕ) ⊆ ↑({288, 336, 4545} : Finset ℕ)

def H2 : Prop :=
  (↑({288, 336, 4545} : Finset ℕ) : Set ℕ) ⊆ {n : ℕ | 0 < n ∧ ¬ IsSquare n ∧ ¬ Rep n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a287116.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a287116_R1
