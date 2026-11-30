import OMAStatements.S_oeis_a214922
import Mathlib

/-!
Reduction of oeis-a214922: split the exceptional-set equality for sums of two
squares and two cubes into the two inclusions.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a214922_R1

open OMA.S_oeis_a214922

def H1 : Prop :=
  {n : ℕ | ¬ ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3} ⊆ ({23} : Set ℕ)

def H2 : Prop :=
  ({23} : Set ℕ) ⊆ {n : ℕ | ¬ ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 + w ^ 3}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214922.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a214922_R1
