import OMAReductions.R_OeisA253187_conjecture_1_R1
import Mathlib

/-! Split at the least n above 150. -/

namespace OMA.R_OeisA253187_conjecture_1_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 150 < n → n = 151 → 0 < OeisA253187.a n
def H2 : Prop := ∀ n : ℕ, 150 < n → n ≠ 151 → 0 < OeisA253187.a n
theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_1_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 151
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_OeisA253187_conjecture_1_R1_H2_R1
