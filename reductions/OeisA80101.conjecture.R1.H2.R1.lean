import OMAReductions.R_OeisA80101_conjecture_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_OeisA80101_conjecture_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 100000 < n → n = 100001 → OeisA80101.a n ≤ 2
def H2 : Prop := ∀ n : ℕ, 100000 < n → n ≠ 100001 → OeisA80101.a n ≤ 2
theorem main : H1 → H2 → OMA.R_OeisA80101_conjecture_R1.H2 := by
  intro hA hB n hc
  by_cases h : n = 100001
  · exact hA n hc h
  · exact hB n hc h
end OMA.R_OeisA80101_conjecture_R1_H2_R1
