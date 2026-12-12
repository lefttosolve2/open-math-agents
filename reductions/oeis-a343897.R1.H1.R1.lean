import OMAReductions.R_oeis_a343897_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a343897_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n ≤ 250 → 3 < n → n = 4 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧
        IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)
def H2 : Prop := ∀ n : ℕ, n ≤ 250 → 3 < n → n ≠ 4 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧
        IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)
theorem main : H1 → H2 → OMA.R_oeis_a343897_R1.H1 := by
  intro hA hB n h250 h3
  by_cases h : n = 4
  · exact hA n h250 h3 h
  · exact hB n h250 h3 h
end OMA.R_oeis_a343897_R1_H1_R1
