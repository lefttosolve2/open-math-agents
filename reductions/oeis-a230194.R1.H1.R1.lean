import OMAReductions.R_oeis_a230194_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a230194_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 5 < n → n ≤ 1005 → n = 6 →
        ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
          (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧ (6 * x + 5).Prime ∧
          (6 * y - 1).Prime ∧ (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧ (6 * (x + y) + 5).Prime ∧
          (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧ (6 * z + 5).Prime
def H2 : Prop := ∀ n : ℕ, 5 < n → n ≤ 1005 → n ≠ 6 →
        ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
          (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧ (6 * x + 5).Prime ∧
          (6 * y - 1).Prime ∧ (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧ (6 * (x + y) + 5).Prime ∧
          (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧ (6 * z + 5).Prime
theorem main : H1 → H2 → OMA.R_oeis_a230194_R1.H1 := by
  intro hA hB n h5 h1005
  by_cases h : n = 6
  · exact hA n h5 h1005 h
  · exact hB n h5 h1005 h
end OMA.R_oeis_a230194_R1_H1_R1
