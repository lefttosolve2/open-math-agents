import OMAReductions.R_OeisA218656_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA218656_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 60 → n = 1 → 0 < OeisA218656.a n
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 60 → n ≠ 1 → 0 < OeisA218656.a n
theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_1_R1.H1 := by
  intro h1 h2 n hn h60
  by_cases h : n = 1
  · exact h1 n hn h60 h
  · exact h2 n hn h60 h
end OMA.R_OeisA218656_conjecture_1_R1_H1_R1
