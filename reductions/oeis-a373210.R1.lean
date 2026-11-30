import OMAStatements.S_oeis_a373210
import Mathlib

/-!
Reduction of oeis-a373210: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a373210_R1

open OMA.S_oeis_a373210

def H1 : Prop := ∀ n : ℕ, Even n → ¬ IsSierpinski (2 * n + 1) → ∃ k : ℕ, 1 ≤ k ∧
    (∀ j : ℕ, j < n → ¬ (2 ^ k + 2 * j + 1).Prime) ∧ (2 ^ k + 2 * n + 1).Prime

def H2 : Prop := ∀ n : ℕ, Odd n → ¬ IsSierpinski (2 * n + 1) → ∃ k : ℕ, 1 ≤ k ∧
    (∀ j : ℕ, j < n → ¬ (2 ^ k + 2 * j + 1).Prime) ∧ (2 ^ k + 2 * n + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373210.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a373210_R1
