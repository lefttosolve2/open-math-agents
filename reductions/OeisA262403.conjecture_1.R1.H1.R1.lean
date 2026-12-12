import OMAReductions.R_OeisA262403_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA262403_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 4 < n → n ≤ 3000 → n = 5 → 0 < OeisA262403.a n
def H2 : Prop := ∀ n : ℕ, 4 < n → n ≤ 3000 → n ≠ 5 → 0 < OeisA262403.a n
theorem main : H1 → H2 → OMA.R_OeisA262403_conjecture_1_R1.H1 := by
  intro h1 h2 n hb hu
  by_cases h : n = 5
  · exact h1 n hb hu h
  · exact h2 n hb hu h
end OMA.R_OeisA262403_conjecture_1_R1_H1_R1
