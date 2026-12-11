import OMAReductions.R_OeisA231577_conjecture_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 480 < n → n ≤ 3873 → n = 481 → 0 < OeisA231577.a n
def H2 : Prop := ∀ n : ℕ, 480 < n → n ≤ 3873 → n ≠ 481 → 0 < OeisA231577.a n
theorem main : H1 → H2 → OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n h480 h3873
  by_cases h : n = 481
  · exact h1 n h480 h3873 h
  · exact h2 n h480 h3873 h
end OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1_H1_R1
