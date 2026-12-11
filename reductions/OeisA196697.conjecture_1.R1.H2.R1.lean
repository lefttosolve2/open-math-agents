import OMAReductions.R_OeisA196697_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA196697_conjecture_1_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 22 < n → n = 23 → 0 < OeisA196697.a n
def H2 : Prop := ∀ n : ℕ, 22 < n → n ≠ 23 → 0 < OeisA196697.a n
theorem main : H1 → H2 → OMA.R_OeisA196697_conjecture_1_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 23
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA196697_conjecture_1_R1_H2_R1
