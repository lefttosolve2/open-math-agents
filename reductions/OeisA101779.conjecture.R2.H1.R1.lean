import OMAReductions.R_OeisA101779_conjecture_R2
import Mathlib

open OeisA101779

/-! Split at the least admissible value. -/

namespace OMA.R_OeisA101779_conjecture_R2_H1_R1

def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 8 → n = 6 → ∃ k : ℕ, Ak n k
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 8 → n ≠ 6 → ∃ k : ℕ, Ak n k
theorem main : H1 → H2 → OMA.R_OeisA101779_conjecture_R2.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 6
  · exact hA n h1 h2  h
  · exact hB n h1 h2  h
end OMA.R_OeisA101779_conjecture_R2_H1_R1
