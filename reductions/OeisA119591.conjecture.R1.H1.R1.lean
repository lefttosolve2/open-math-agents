import OMAReductions.R_OeisA119591_conjecture_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_OeisA119591_conjecture_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 19 → n = 2 → ∃ k > 0, (2 * n ^ k - 1).Prime
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 19 → n ≠ 2 → ∃ k > 0, (2 * n ^ k - 1).Prime
theorem main : H1 → H2 → OMA.R_OeisA119591_conjecture_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 2
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_OeisA119591_conjecture_R1_H1_R1
