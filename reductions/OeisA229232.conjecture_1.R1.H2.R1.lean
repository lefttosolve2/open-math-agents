import OMAReductions.R_OeisA229232_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA229232_conjecture_1_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 120 < n → n ≠ 13 → n = 121 → 0 < OeisA229232.a n
def H2 : Prop := ∀ n : ℕ, 120 < n → n ≠ 13 → n ≠ 121 → 0 < OeisA229232.a n
theorem main : H1 → H2 → OMA.R_OeisA229232_conjecture_1_R1.H2 := by
  intro h1 h2 n hn h13
  by_cases h : n = 121
  · exact h1 n hn h13 h
  · exact h2 n hn h13 h
end OMA.R_OeisA229232_conjecture_1_R1_H2_R1
