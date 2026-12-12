import OMAReductions.R_oeis_a343950_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a343950_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n ≤ 150 → 7 < n → n = 8 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (∃ k : ℕ, 1 ≤ k ∧ (y = 2 ^ k ∨ z = 2 ^ k)) ∧ IsSquare (x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2)
def H2 : Prop := ∀ n : ℕ, n ≤ 150 → 7 < n → n ≠ 8 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (∃ k : ℕ, 1 ≤ k ∧ (y = 2 ^ k ∨ z = 2 ^ k)) ∧ IsSquare (x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2)
theorem main : H1 → H2 → OMA.R_oeis_a343950_R1.H1 := by
  intro hA hB n h150 h7
  by_cases h : n = 8
  · exact hA n h150 h7 h
  · exact hB n h150 h7 h
end OMA.R_oeis_a343950_R1_H1_R1
