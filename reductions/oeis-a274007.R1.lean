import OMAStatements.S_oeis_a274007
import Mathlib

/-!
Reduction of oeis-a274007: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a274007_R1

open OMA.S_oeis_a274007

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 11, 57, 198, 229, 232, 1168, 2624} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 11, 57, 198, 229, 232, 1168, 2624} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274007.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a274007_R1
