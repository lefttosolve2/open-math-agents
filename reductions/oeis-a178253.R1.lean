import OMAStatements.S_oeis_a178253
import Mathlib

/-!
Reduction of oeis-a178253: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a178253_R1

open OMA.S_oeis_a178253

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ m : ℕ, 0 < m ∧ IsOdious (evil n ^ m)

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ m : ℕ, 0 < m ∧ IsOdious (evil n ^ m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178253.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a178253_R1
