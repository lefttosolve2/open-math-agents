import OMAReductions.R_OeisA212496_conjecture_4_R1
import Mathlib
namespace OMA.R_OeisA212496_conjecture_4_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 80 → n = 1 → OeisA212496.b n < 0
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≤ 80 → n ≠ 1 → OeisA212496.b n < 0
theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_4_R1.H1 := by
  intro h1 h2 n hn h80
  by_cases h : n = 1
  · exact h1 n hn h80 h
  · exact h2 n hn h80 h
end OMA.R_OeisA212496_conjecture_4_R1_H1_R1
