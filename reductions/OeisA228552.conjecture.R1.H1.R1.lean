import OMAReductions.R_OeisA228552_conjecture_R1
import Mathlib
namespace OMA.R_OeisA228552_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 15 < n → n ≤ 400 → n = 16 → OeisA228552.a n > 0
def H2 : Prop := ∀ n : ℕ, 15 < n → n ≤ 400 → n ≠ 16 → OeisA228552.a n > 0
theorem main : H1 → H2 → OMA.R_OeisA228552_conjecture_R1.H1 := by
  intro h1 h2 n h15 h400
  by_cases h : n = 16
  · exact h1 n h15 h400 h
  · exact h2 n h15 h400 h
end OMA.R_OeisA228552_conjecture_R1_H1_R1
