import OMAStatements.S_oeis_a275300
import Mathlib

/-!
Reduction of oeis-a275300: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a275300_R1

open OMA.S_oeis_a275300

def H1 : Prop := ∀ n : ℕ, Even n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 5, 12, 20, 23, 31, 47, 71, 103, 148, 164} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, Odd n → 0 < a n ∧ (a n = 1 → n ∈ ({0, 5, 12, 20, 23, 31, 47, 71, 103, 148, 164} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275300.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a275300_R1
