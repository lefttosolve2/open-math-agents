import OMAReductions.R_OeisA261627_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA261627_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≤ 1000000000 → n = 7 → 0 < OeisA261627.a n
def H2 : Prop := ∀ n : ℕ, 6 < n → n ≤ 1000000000 → n ≠ 7 → 0 < OeisA261627.a n
theorem main : H1 → H2 → OMA.R_OeisA261627_conjecture_1_R1.H1 := by
  intro h1 h2 n h6 h1e9
  by_cases h : n = 7
  · exact h1 n h6 h1e9 h
  · exact h2 n h6 h1e9 h
end OMA.R_OeisA261627_conjecture_1_R1_H1_R1
