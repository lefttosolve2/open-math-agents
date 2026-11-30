import OMAStatements.S_oeis_a306462
import Mathlib

/-!
Reduction of oeis-a306462: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a306462_R1

open OMA.S_oeis_a306462

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (0 < a n ∧ (a n = 1 → n ∈ ({1, 4, 5, 14, 19} : Finset ℕ)))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (0 < a n ∧ (a n = 1 → n ∈ ({1, 4, 5, 14, 19} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306462.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a306462_R1
