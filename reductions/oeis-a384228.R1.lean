import OMAStatements.S_oeis_a384228
import Mathlib

/-!
Reduction of oeis-a384228: split the unique common-term characterization into
the two directions of the biconditional.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a384228_R1

open OMA.S_oeis_a384228

def H1 : Prop := ∀ k : ℕ, InA384228 k ∧ InA388408 k → k = 2

def H2 : Prop := ∀ k : ℕ, k = 2 → InA384228 k ∧ InA388408 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a384228.main := by
  intro h1 h2 k
  constructor
  · exact h1 k
  · exact h2 k

end OMA.R_oeis_a384228_R1
