import OMAReductions.R_OeisA236998_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA236998_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 8 < n → n ≤ 100 → n = 9 → 0 < OeisA236998.a n
def H2 : Prop := ∀ n : ℕ, 8 < n → n ≤ 100 → n ≠ 9 → 0 < OeisA236998.a n
theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_1_R1.H1 := by
  intro h1 h2 n hn h100
  by_cases h : n = 9
  · exact h1 n hn h100 h
  · exact h2 n hn h100 h
end OMA.R_OeisA236998_conjecture_1_R1_H1_R1
