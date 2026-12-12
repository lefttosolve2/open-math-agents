import OMAReductions.R_oeis_a250204_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a250204_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n < 174308 → n % 5 ≠ 4 → n ≤ 116 → n = 1 → ∃ k : ℕ, 0 < k ∧ (n * 6 ^ k + 1).Prime
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n < 174308 → n % 5 ≠ 4 → n ≤ 116 → n ≠ 1 → ∃ k : ℕ, 0 < k ∧ (n * 6 ^ k + 1).Prime
theorem main : H1 → H2 → OMA.R_oeis_a250204_R1.H1 := by
  intro h1 h2 n h1n h174 h5 h116
  by_cases h : n = 1
  · exact h1 n h1n h174 h5 h116 h
  · exact h2 n h1n h174 h5 h116 h
end OMA.R_oeis_a250204_R1_H1_R1
