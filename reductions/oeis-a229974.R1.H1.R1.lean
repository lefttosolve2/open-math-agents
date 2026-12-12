import OMAReductions.R_oeis_a229974_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a229974_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 810 → n = 4 →
        ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
          (2 * x - 1).Prime ∧ (2 * x + 1).Prime ∧ (2 * x * y - 1).Prime ∧ (2 * x * y + 1).Prime ∧
          (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
def H2 : Prop := ∀ n : ℕ, 3 < n → n ≤ 810 → n ≠ 4 →
        ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
          (2 * x - 1).Prime ∧ (2 * x + 1).Prime ∧ (2 * x * y - 1).Prime ∧ (2 * x * y + 1).Prime ∧
          (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
theorem main : H1 → H2 → OMA.R_oeis_a229974_R1.H1 := by
  intro hA hB n h3 h810
  by_cases h : n = 4
  · exact hA n h3 h810 h
  · exact hB n h3 h810 h
end OMA.R_oeis_a229974_R1_H1_R1
