import OMAReductions.R_OeisA231577_conjecture_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 3873 < n → n ≤ 14244 → n = 3874 → 0 < OeisA231577.a n
def H2 : Prop := ∀ n : ℕ, 3873 < n → n ≤ 14244 → n ≠ 3874 → 0 < OeisA231577.a n
theorem main : H1 → H2 → OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n h3873 hu
  by_cases h : n = 3874
  · exact h1 n h3873 hu h
  · exact h2 n h3873 hu h
end OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1_H2_R1
