import OMAReductions.R_OeisA2326_conjecture1_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_OeisA2326_conjecture1_R1_H2_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → 1000000 ≤ p → p = 1000003 → ¬ p ^ 3 ∣ 2 ^ (p - 1) - 1
def H2 : Prop := ∀ p : ℕ, p.Prime → 1000000 ≤ p → p ≠ 1000003 → ¬ p ^ 3 ∣ 2 ^ (p - 1) - 1
theorem main : H1 → H2 → OMA.R_OeisA2326_conjecture1_R1.H2 := by
  intro hA hB p
  intro h1
  intro h2
  by_cases h : p = 1000003
  · exact hA p h1 h2 h
  · exact hB p h1 h2 h
end OMA.R_OeisA2326_conjecture1_R1_H2_R1
