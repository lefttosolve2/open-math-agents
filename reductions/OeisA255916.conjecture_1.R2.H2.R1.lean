import OMAReductions.R_OeisA255916_conjecture_1_R2
import Mathlib

/-! Split at the least n above 40. -/

namespace OMA.R_OeisA255916_conjecture_1_R2_H2_R1
def H1 : Prop := ∀ n : ℕ, 40 < n → n = 41 → 0 < OeisA255916.a n
def H2 : Prop := ∀ n : ℕ, 40 < n → n ≠ 41 → 0 < OeisA255916.a n
theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R2.H2 := by
  intro hA hB n hn
  by_cases h : n = 41
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_OeisA255916_conjecture_1_R2_H2_R1
