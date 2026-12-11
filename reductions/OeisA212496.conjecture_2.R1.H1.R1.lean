import OMAReductions.R_OeisA212496_conjecture_2_R1
import Mathlib
namespace OMA.R_OeisA212496_conjecture_2_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 324 < n → n ≤ 500 → n = 325 → Real.sqrt (n : ℝ) < (OeisA212496.a n : ℝ)
def H2 : Prop := ∀ n : ℕ, 324 < n → n ≤ 500 → n ≠ 325 → Real.sqrt (n : ℝ) < (OeisA212496.a n : ℝ)
theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_2_R1.H1 := by
  intro h1 h2 n hn h500
  by_cases h : n = 325
  · exact h1 n hn h500 h
  · exact h2 n hn h500 h
end OMA.R_OeisA212496_conjecture_2_R1_H1_R1
