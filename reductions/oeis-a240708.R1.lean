import OMAStatements.S_oeis_a240708
import Mathlib

/-!
Reduction of oeis-a240708: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a240708_R1

open OMA.S_oeis_a240708

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Even n → ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240708.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a240708_R1
