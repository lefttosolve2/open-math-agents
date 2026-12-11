import OMAReductions.R_OeisA219023_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA219023_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 2732 < n → n ≤ 14000000 → n = 2733 → 0 < OeisA219023.a n
def H2 : Prop := ∀ n : ℕ, 2732 < n → n ≤ 14000000 → n ≠ 2733 → 0 < OeisA219023.a n
theorem main : H1 → H2 → OMA.R_OeisA219023_conjecture_1_R1.H1 := by
  intro h1 h2 n h2732 hu
  by_cases h : n = 2733
  · exact h1 n h2732 hu h
  · exact h2 n h2732 hu h
end OMA.R_OeisA219023_conjecture_1_R1_H1_R1
