import OMAReductions.R_OeisA231577_conjecture_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1_H4_R1
def H1 : Prop := ∀ n : ℕ, 15528 < n → n ≤ 20000 → n = 15529 → 0 < OeisA231577.a n
def H2 : Prop := ∀ n : ℕ, 15528 < n → n ≤ 20000 → n ≠ 15529 → 0 < OeisA231577.a n
theorem main : H1 → H2 → OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 n h15528 hu
  by_cases h : n = 15529
  · exact h1 n h15528 hu h
  · exact h2 n h15528 hu h
end OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1_H4_R1
