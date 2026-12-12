import OMAReductions.R_OeisA219838_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA219838_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 100000000 → n = 2 → 0 < OeisA219838.a n
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 100000000 → n ≠ 2 → 0 < OeisA219838.a n
theorem main : H1 → H2 → OMA.R_OeisA219838_conjecture_1_R1.H1 := by
  intro h1 h2 n h1n hu
  by_cases h : n = 2
  · exact h1 n h1n hu h
  · exact h2 n h1n hu h
end OMA.R_OeisA219838_conjecture_1_R1_H1_R1
