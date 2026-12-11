import OMAReductions.R_oeis_a074063_R1
import Mathlib

/-! Split at the lower bound. -/

namespace OMA.R_oeis_a074063_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 58 ≤ n → n ≤ 200 → n = 58 → OMA.S_oeis_a074063.Exists n
def H2 : Prop := ∀ n : ℕ, 58 ≤ n → n ≤ 200 → n ≠ 58 → OMA.S_oeis_a074063.Exists n
theorem main : H1 → H2 → OMA.R_oeis_a074063_R1.H1 := by
  intro h1 h2 n h58 h200
  by_cases h : n = 58
  · exact h1 n h58 h200 h
  · exact h2 n h58 h200 h
end OMA.R_oeis_a074063_R1_H1_R1
