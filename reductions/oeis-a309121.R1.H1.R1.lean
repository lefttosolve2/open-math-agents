import OMAReductions.R_oeis_a309121_R1
import Mathlib

/-! Split at the least j in the range. -/

namespace OMA.R_oeis_a309121_R1_H1_R1
def H1 : Prop := ∀ j : ℕ, 1 ≤ j → j ≤ 200 → j = 1 → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2
def H2 : Prop := ∀ j : ℕ, 1 ≤ j → j ≤ 200 → j ≠ 1 → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2
theorem main : H1 → H2 → OMA.R_oeis_a309121_R1.H1 := by
  intro h1 h2 j hj h200
  by_cases h : j = 1
  · exact h1 j hj h200 h
  · exact h2 j hj h200 h
end OMA.R_oeis_a309121_R1_H1_R1
