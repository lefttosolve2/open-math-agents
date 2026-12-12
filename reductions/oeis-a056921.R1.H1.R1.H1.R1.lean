import OMAReductions.R_oeis_a056921_R1_H1_R1
import Mathlib

open OMA.S_oeis_a056921

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a056921_R1_H1_R1_H1_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → 768 ≤ p → p % 4 = 3 → p = 768 → ¬ p ∣ a (p - 1)
def H2 : Prop := ∀ p : ℕ, p.Prime → 768 ≤ p → p % 4 = 3 → p ≠ 768 → ¬ p ∣ a (p - 1)
theorem main : H1 → H2 → OMA.R_oeis_a056921_R1_H1_R1.H1 := by
  intro hA hB p
  intro h1
  intro h2
  intro h3
  by_cases h : p = 768
  · exact hA p h1 h2 h3 h
  · exact hB p h1 h2 h3 h
end OMA.R_oeis_a056921_R1_H1_R1_H1_R1
