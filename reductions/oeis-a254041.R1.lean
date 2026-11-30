import OMAStatements.S_oeis_a254041
import Mathlib

/-!
Reduction of oeis-a254041: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a254041_R1

open OMA.S_oeis_a254041

def H1 : Prop := ∀ n : ℕ, 4 < n → Even n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

def H2 : Prop := ∀ n : ℕ, 4 < n → Odd n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254041.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a254041_R1
