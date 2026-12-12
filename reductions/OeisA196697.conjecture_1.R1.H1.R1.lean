import OMAReductions.R_OeisA196697_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA196697_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 22 → n = 1 → 0 < OeisA196697.a n
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 22 → n ≠ 1 → 0 < OeisA196697.a n
theorem main : H1 → H2 → OMA.R_OeisA196697_conjecture_1_R1.H1 := by
  intro h1 h2 n hn h22
  by_cases h : n = 1
  · exact h1 n hn h22 h
  · exact h2 n hn h22 h
end OMA.R_OeisA196697_conjecture_1_R1_H1_R1
