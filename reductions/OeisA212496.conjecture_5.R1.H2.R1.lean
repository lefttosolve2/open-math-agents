import OMAReductions.R_OeisA212496_conjecture_5_R1
import Mathlib
namespace OMA.R_OeisA212496_conjecture_5_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 80 < n → n = 81 → (OeisA212496.b n : ℝ) < -1 / Real.sqrt (n : ℝ)
def H2 : Prop := ∀ n : ℕ, 80 < n → n ≠ 81 → (OeisA212496.b n : ℝ) < -1 / Real.sqrt (n : ℝ)
theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_5_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 81
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA212496_conjecture_5_R1_H2_R1
