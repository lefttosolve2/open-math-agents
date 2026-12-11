import OMAReductions.R_OeisA210186_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA210186_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → n = 1 → (OeisA210186.a n).Prime
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → n ≠ 1 → (OeisA210186.a n).Prime
theorem main : H1 → H2 → OMA.R_OeisA210186_conjecture_1_R1.H1 := by
  intro h1 h2 n h1n h3000
  by_cases h : n = 1
  · exact h1 n h1n h3000 h
  · exact h2 n h1n h3000 h
end OMA.R_OeisA210186_conjecture_1_R1_H1_R1
