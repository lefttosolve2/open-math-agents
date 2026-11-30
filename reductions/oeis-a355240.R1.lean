import OMAStatements.S_oeis_a355240
import Mathlib

/-!
Reduction of oeis-a355240: split the finite-set conjecture into the two
inclusions.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a355240_R1

open OMA.S_oeis_a355240

def H1 : Prop :=
  {L : ℕ | ∃ k : ℕ, Counted k L} ⊆ ({3, 8, 13, 44, 75, 88, 101, 119} : Set ℕ)

def H2 : Prop :=
  ({3, 8, 13, 44, 75, 88, 101, 119} : Set ℕ) ⊆ {L : ℕ | ∃ k : ℕ, Counted k L}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355240.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a355240_R1
