import OMAReductions.R_oeis_a374645_R1
import Mathlib

/-! Split at the least positive i. -/

namespace OMA.R_oeis_a374645_R1_H1_R1

open OMA.S_oeis_a374645

def H1 : Prop := ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i = 1 → a i = a j → i = j
def H2 : Prop := ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ 1 → a i = a j → i = j
theorem main : H1 → H2 → OMA.R_oeis_a374645_R1.H1 := by
  intro h1 h2 i j hi hj
  by_cases h : i = 1
  · exact h1 i j hi hj h
  · exact h2 i j hi hj h
end OMA.R_oeis_a374645_R1_H1_R1
