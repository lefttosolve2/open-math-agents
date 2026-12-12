import OMAReductions.R_oeis_a075248_R1
import Mathlib

/-! Split at the least n at or above 2. -/

namespace OMA.R_oeis_a075248_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 300 → n = 2 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = n * (x * y + y * z + z * x)
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 300 → n ≠ 2 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = n * (x * y + y * z + z * x)
theorem main : H1 → H2 → OMA.R_oeis_a075248_R1.H1 := by
  intro hA hB n h2 h300
  by_cases h : n = 2
  · exact hA n h2 h300 h
  · exact hB n h2 h300 h
end OMA.R_oeis_a075248_R1_H1_R1
