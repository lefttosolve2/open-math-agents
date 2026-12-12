import OMAReductions.R_OeisA262781_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA262781_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≤ 150 → n = 7 → 0 < OeisA262781.a n
def H2 : Prop := ∀ n : ℕ, 6 < n → n ≤ 150 → n ≠ 7 → 0 < OeisA262781.a n
theorem main : H1 → H2 → OMA.R_OeisA262781_conjecture_1_R1.H1 := by
  intro h1 h2 n h6 hu
  by_cases h : n = 7
  · exact h1 n h6 hu h
  · exact h2 n h6 hu h
end OMA.R_OeisA262781_conjecture_1_R1_H1_R1
