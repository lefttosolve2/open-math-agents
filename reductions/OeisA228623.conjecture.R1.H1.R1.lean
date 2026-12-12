import OMAReductions.R_OeisA228623_conjecture_R1
import Mathlib
namespace OMA.R_OeisA228623_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 120 < n → n ≤ 700 → Odd n → n = 121 → OeisA228623.a n ≠ 0
def H2 : Prop := ∀ n : ℕ, 120 < n → n ≤ 700 → Odd n → n ≠ 121 → OeisA228623.a n ≠ 0
theorem main : H1 → H2 → OMA.R_OeisA228623_conjecture_R1.H1 := by
  intro h1 h2 n h120 h700 hodd
  by_cases h : n = 121
  · exact h1 n h120 h700 hodd h
  · exact h2 n h120 h700 hodd h
end OMA.R_OeisA228623_conjecture_R1_H1_R1
