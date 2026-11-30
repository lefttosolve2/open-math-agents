import OMAStatements.S_oeis_a213883
import Mathlib

/-!
Reduction of oeis-a213883: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a213883_R1

open OMA.S_oeis_a213883

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k j : ℕ, 1 ≤ k ∧ j ≤ 9 ∧ ((10 ^ k - j) * 10 ^ n - 1).Prime

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k j : ℕ, 1 ≤ k ∧ j ≤ 9 ∧ ((10 ^ k - j) * 10 ^ n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213883.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a213883_R1
