import OMAReductions.R_OeisA34694_conjecture_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_OeisA34694_conjecture_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 10000 → n = 2 → OeisA34694.a n < n ^ 2
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 10000 → n ≠ 2 → OeisA34694.a n < n ^ 2
theorem main : H1 → H2 → OMA.R_OeisA34694_conjecture_R1.H1 := by
  intro hA hB n h1 h10000
  by_cases h : n = 2
  · exact hA n h1 h10000 h
  · exact hB n h1 h10000 h
end OMA.R_OeisA34694_conjecture_R1_H1_R1
