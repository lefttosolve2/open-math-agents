import OMAStatements.S_oeis_a262785
import Mathlib

/-!
Reduction of oeis-a262785: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a262785_R1

open OMA.S_oeis_a262785

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (0 < a n ∧ (a n = 1 → n ∈ ({1, 2, 9, 34, 45, 49, 72, 97, 241, 337, 538} : Finset ℕ)))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (0 < a n ∧ (a n = 1 → n ∈ ({1, 2, 9, 34, 45, 49, 72, 97, 241, 337, 538} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262785.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a262785_R1
