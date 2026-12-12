import OMAReductions.R_oeis_a322605_R1
import Mathlib

open OMA.S_oeis_a322605

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a322605_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 44 < k → k = 45 → ¬ P k
def H2 : Prop := ∀ k : ℕ, 44 < k → k ≠ 45 → ¬ P k
theorem main : H1 → H2 → OMA.R_oeis_a322605_R1.H2 := by
  intro hA hB k hc
  by_cases h : k = 45
  · exact hA k hc h
  · exact hB k hc h
end OMA.R_oeis_a322605_R1_H2_R1
