import OMAReductions.R_OeisA233566_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA233566_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 10000 → n = 4 → 0 < OeisA233566.a n
def H2 : Prop := ∀ n : ℕ, 3 < n → n ≤ 10000 → n ≠ 4 → 0 < OeisA233566.a n
theorem main : H1 → H2 → OMA.R_OeisA233566_conjecture_1_R1.H1 := by
  intro h1 h2 n h3 h10000
  by_cases h : n = 4
  · exact h1 n h3 h10000 h
  · exact h2 n h3 h10000 h
end OMA.R_OeisA233566_conjecture_1_R1_H1_R1
