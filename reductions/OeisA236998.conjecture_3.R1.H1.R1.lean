import OMAReductions.R_OeisA236998_conjecture_3_R1
import Mathlib

/-! Split at the least admissible n above the exclusion list. -/

namespace OMA.R_OeisA236998_conjecture_3_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≠ 4 → n ≠ 7 → n ≠ 60 → n ≠ 199 → n ≠ 267 → n ≤ 401 → n = 2 →
        ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k * (n - k).totient)
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≠ 4 → n ≠ 7 → n ≠ 60 → n ≠ 199 → n ≠ 267 → n ≤ 401 → n ≠ 2 →
        ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k * (n - k).totient)
theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_3_R1.H1 := by
  intro hA hB n h1 h4 h7 h60 h199 h267 h401
  by_cases h : n = 2
  · exact hA n h1 h4 h7 h60 h199 h267 h401 h
  · exact hB n h1 h4 h7 h60 h199 h267 h401 h
end OMA.R_OeisA236998_conjecture_3_R1_H1_R1
