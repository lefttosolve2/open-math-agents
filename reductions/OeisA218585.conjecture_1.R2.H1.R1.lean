import OMAReductions.R_OeisA218585_conjecture_1_R2
import Mathlib
namespace OMA.R_OeisA218585_conjecture_1_R2_H1_R1
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 100 → n ≠ 8 → n = 2 → 0 < OeisA218585.a n
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 100 → n ≠ 8 → n ≠ 2 → 0 < OeisA218585.a n
theorem main : H1 → H2 → OMA.R_OeisA218585_conjecture_1_R2.H1 := by
  intro h1 h2 n h2n h100 h8
  by_cases h : n = 2
  · exact h1 n h2n h100 h8 h
  · exact h2 n h2n h100 h8 h
end OMA.R_OeisA218585_conjecture_1_R2_H1_R1
