import OMAReductions.R_OeisA228623_conjecture_R1
import Mathlib
namespace OMA.R_OeisA228623_conjecture_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 700 < n → Odd n → n = 701 → OeisA228623.a n ≠ 0
def H2 : Prop := ∀ n : ℕ, 700 < n → Odd n → n ≠ 701 → OeisA228623.a n ≠ 0
theorem main : H1 → H2 → OMA.R_OeisA228623_conjecture_R1.H2 := by
  intro h1 h2 n hn hodd
  by_cases h : n = 701
  · exact h1 n hn hodd h
  · exact h2 n hn hodd h
end OMA.R_OeisA228623_conjecture_R1_H2_R1
