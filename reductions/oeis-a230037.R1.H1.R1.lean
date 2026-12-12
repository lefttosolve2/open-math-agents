import OMAReductions.R_oeis_a230037_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a230037_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 1002 → n = 3 →
        ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
          (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
          (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
def H2 : Prop := ∀ n : ℕ, 2 < n → n ≤ 1002 → n ≠ 3 →
        ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
          (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
          (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
theorem main : H1 → H2 → OMA.R_oeis_a230037_R1.H1 := by
  intro hA hB n h2 h1002
  by_cases h : n = 3
  · exact hA n h2 h1002 h
  · exact hB n h2 h1002 h
end OMA.R_oeis_a230037_R1_H1_R1
