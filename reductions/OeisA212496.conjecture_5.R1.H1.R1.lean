import OMAReductions.R_OeisA212496_conjecture_5_R1
import Mathlib
namespace OMA.R_OeisA212496_conjecture_5_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 80 → n = 2 → (OeisA212496.b n : ℝ) < -1 / Real.sqrt (n : ℝ)
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 80 → n ≠ 2 → (OeisA212496.b n : ℝ) < -1 / Real.sqrt (n : ℝ)
theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_5_R1.H1 := by
  intro h1 h2 n hn h80
  by_cases h : n = 2
  · exact h1 n hn h80 h
  · exact h2 n hn h80 h
end OMA.R_OeisA212496_conjecture_5_R1_H1_R1
