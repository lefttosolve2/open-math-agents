import OMAReductions.R_OeisA216265_conjecture_R1
import Mathlib
namespace OMA.R_OeisA216265_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 13 < n → n ≤ 2000 → n = 14 → 0 < OeisA216265.a n
def H2 : Prop := ∀ n : ℕ, 13 < n → n ≤ 2000 → n ≠ 14 → 0 < OeisA216265.a n
theorem main : H1 → H2 → OMA.R_OeisA216265_conjecture_R1.H1 := by
  intro h1 h2 n h13 h2000
  by_cases h : n = 14
  · exact h1 n h13 h2000 h
  · exact h2 n h13 h2000 h
end OMA.R_OeisA216265_conjecture_R1_H1_R1
