import OMAStatements.S_oeis_a214891
import Mathlib

/-!
Reduction of oeis-a214891: split the quaternary form exceptional-set equality
into the two inclusions.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a214891_R1

open OMA.S_oeis_a214891

def H1 : Prop :=
  {n : ℕ | ¬ ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4} ⊆
    {n : ℕ | ∃ k : ℕ, ∃ m ∈ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ),
      n = 16 ^ k * m}

def H2 : Prop :=
  {n : ℕ | ∃ k : ℕ, ∃ m ∈ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ),
      n = 16 ^ k * m} ⊆
    {n : ℕ | ¬ ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214891.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a214891_R1
