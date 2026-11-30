import OMAStatements.S_oeis_a247341
import Mathlib

/-!
Reduction of oeis-a247341: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a247341_R1

open OMA.S_oeis_a247341

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, 1 ≤ k ∧ (2 ^ n * 10 ^ k + (10 ^ k - 1) / 3).Prime

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ (2 ^ n * 10 ^ k + (10 ^ k - 1) / 3).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247341.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a247341_R1
