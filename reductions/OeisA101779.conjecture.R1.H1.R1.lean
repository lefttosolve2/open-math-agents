import OMAReductions.R_OeisA101779_conjecture_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_OeisA101779_conjecture_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 6 → n = 1 → ∃ k : ℕ, OeisA101779.Ak n k
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 6 → n ≠ 1 → ∃ k : ℕ, OeisA101779.Ak n k
theorem main : H1 → H2 → OMA.R_OeisA101779_conjecture_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 1
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_OeisA101779_conjecture_R1_H1_R1
