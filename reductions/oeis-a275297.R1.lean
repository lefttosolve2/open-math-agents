import OMAStatements.S_oeis_a275297
import Mathlib

/-!
Reduction of oeis-a275297: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a275297_R1

open OMA.S_oeis_a275297

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 3, 7, 8, 11, 12, 15, 23, 24, 32, 39, 47, 71, 103, 120, 136, 159, 176, 183, 218,
      359, 463} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 3, 7, 8, 11, 12, 15, 23, 24, 32, 39, 47, 71, 103, 120, 136, 159, 176, 183, 218,
      359, 463} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275297.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a275297_R1
