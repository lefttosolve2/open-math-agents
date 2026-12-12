import OMAReductions.R_OeisA238902_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA238902_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 200000 → n = 1 → 0 < OeisA238902.a n
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≤ 200000 → n ≠ 1 → 0 < OeisA238902.a n
theorem main : H1 → H2 → OMA.R_OeisA238902_conjecture_1_R1.H1 := by
  intro h1 h2 n hb hu
  by_cases h : n = 1
  · exact h1 n hb hu h
  · exact h2 n hb hu h
end OMA.R_OeisA238902_conjecture_1_R1_H1_R1
