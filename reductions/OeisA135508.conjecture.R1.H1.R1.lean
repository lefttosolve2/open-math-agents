import OMAReductions.R_OeisA135508_conjecture_R1
import Mathlib

open OeisA135508

/-! Split at the least admissible value. -/

namespace OMA.R_OeisA135508_conjecture_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n = 4 → 3 ∣ x n
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≠ 4 → 3 ∣ x n
theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1.H1 := by
  intro hA hB n hc
  by_cases h : n = 4
  · exact hA n hc h
  · exact hB n hc h
end OMA.R_OeisA135508_conjecture_R1_H1_R1
