import OMAReductions.R_OeisA237413_conjecture_R1
import Mathlib
namespace OMA.R_OeisA237413_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 10000 → n = 2 → 0 < OeisA237413.a n
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 10000 → n ≠ 2 → 0 < OeisA237413.a n
theorem main : H1 → H2 → OMA.R_OeisA237413_conjecture_R1.H1 := by
  intro h1 h2 n h1n h10000
  by_cases h : n = 2
  · exact h1 n h1n h10000 h
  · exact h2 n h1n h10000 h
end OMA.R_OeisA237413_conjecture_R1_H1_R1
