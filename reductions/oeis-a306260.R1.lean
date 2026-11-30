import OMAStatements.S_oeis_a306260
import Mathlib

/-!
Reduction of oeis-a306260: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a306260_R1

open OMA.S_oeis_a306260

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 1, 2, 4, 7, 9, 11, 14, 23, 25, 28, 37} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 1, 2, 4, 7, 9, 11, 14, 23, 25, 28, 37} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306260.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a306260_R1
