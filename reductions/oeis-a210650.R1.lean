import OMAStatements.S_oeis_a210650
import Mathlib

/-!
Reduction of oeis-a210650: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a210650_R1

open OMA.S_oeis_a210650

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    (((2 ^ k - 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k - 1) * 2 ^ n + 1).Prime ∨
      ((2 ^ k + 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n + 1).Prime)

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    (((2 ^ k - 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k - 1) * 2 ^ n + 1).Prime ∨
      ((2 ^ k + 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n + 1).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210650.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a210650_R1
