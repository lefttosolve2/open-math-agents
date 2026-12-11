import OMAReductions.R_OeisA212496_conjecture_2_R1
import Mathlib
namespace OMA.R_OeisA212496_conjecture_2_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 500 < n → n = 501 → Real.sqrt (n : ℝ) < (OeisA212496.a n : ℝ)
def H2 : Prop := ∀ n : ℕ, 500 < n → n ≠ 501 → Real.sqrt (n : ℝ) < (OeisA212496.a n : ℝ)
theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 501
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA212496_conjecture_2_R1_H2_R1
