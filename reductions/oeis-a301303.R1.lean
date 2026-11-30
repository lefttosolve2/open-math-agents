import OMAStatements.S_oeis_a301303
import Mathlib

/-!
Reduction of oeis-a301303: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a301303_R1

open OMA.S_oeis_a301303

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (0 < a n ∧ (a n = 1 → (∃ k : ℕ, n = 2 ^ k) ∨ n ∈ ({3, 7, 115, 151, 219, 267, 1151, 1367} : Finset ℕ)))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (0 < a n ∧ (a n = 1 → (∃ k : ℕ, n = 2 ^ k) ∨ n ∈ ({3, 7, 115, 151, 219, 267, 1151, 1367} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301303.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a301303_R1
