import OMAReductions.R_OeisA228552_conjecture_R2
import Mathlib
namespace OMA.R_OeisA228552_conjecture_R2_H2_R1
def H1 : Prop := ∀ (n : ℕ), 15 < n → n = 16 → OeisA69191.a n ≠ 0
def H2 : Prop := ∀ (n : ℕ), 15 < n → n ≠ 16 → OeisA69191.a n ≠ 0
theorem main : H1 → H2 → OMA.R_OeisA228552_conjecture_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 16
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA228552_conjecture_R2_H2_R1
