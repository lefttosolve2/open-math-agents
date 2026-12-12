import OMAReductions.R_Andrica_andrica_conjecture_R1_H1_R1
import Mathlib

/-! Split at the least admissible k. -/

namespace OMA.R_Andrica_andrica_conjecture_R1_H1_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 9 ≤ k → k = 9 →
        ∃ p : ℕ, k * (k + 1) < p ∧ p < (k + 1) ^ 2 ∧
          (p % 6 = 1 ∨ p % 6 = 5) ∧
          ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ k → ¬ q ∣ p
def H2 : Prop := ∀ k : ℕ, 9 ≤ k → k ≠ 9 →
        ∃ p : ℕ, k * (k + 1) < p ∧ p < (k + 1) ^ 2 ∧
          (p % 6 = 1 ∨ p % 6 = 5) ∧
          ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ k → ¬ q ∣ p
theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1_H1_R1.H2 := by
  intro hA hB k h9
  by_cases h : k = 9
  · exact hA k h9 h
  · exact hB k h9 h
end OMA.R_Andrica_andrica_conjecture_R1_H1_R1_H2_R1
