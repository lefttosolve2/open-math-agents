import OMAStatements.S_oeis_a383730
import Mathlib

/-!
Reduction of oeis-a383730: split unboundedness of the range from finiteness of fibers.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a383730_R1

open OMA.S_oeis_a383730

def H1 : Prop := ¬ BddAbove (Set.range a) ∧ ¬ BddBelow (Set.range a)

def H2 : Prop := ∀ z : ℤ, {n : ℕ | a n = z}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383730.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a383730_R1
