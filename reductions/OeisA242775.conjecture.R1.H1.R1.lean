import OMAReductions.R_OeisA242775_conjecture_R1
import Mathlib
namespace OMA.R_OeisA242775_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 30 → n = 4 → 0 < OeisA242775.a n
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 30 → n ≠ 4 → 0 < OeisA242775.a n
theorem main : H1 → H2 → OMA.R_OeisA242775_conjecture_R1.H1 := by
  intro h1 h2 n h4 hu
  by_cases h : n = 4
  · exact h1 n h4 hu h
  · exact h2 n h4 hu h
end OMA.R_OeisA242775_conjecture_R1_H1_R1
