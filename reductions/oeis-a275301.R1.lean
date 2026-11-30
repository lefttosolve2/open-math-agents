import OMAStatements.S_oeis_a275301
import Mathlib

/-!
Reduction of oeis-a275301: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a275301_R1

open OMA.S_oeis_a275301

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 5, 6, 7, 8, 11, 14, 15, 30, 78, 90, 93, 106, 111, 117, 125, 223, 335} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 5, 6, 7, 8, 11, 14, 15, 30, 78, 90, 93, 106, 111, 117, 125, 223, 335} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275301.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a275301_R1
