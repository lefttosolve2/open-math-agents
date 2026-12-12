import OMAReductions.R_oeis_a079098_R1
import Mathlib

/-! Split at the least positive i. -/

namespace OMA.R_oeis_a079098_R1_H2_R1

open OMA.S_oeis_a079098

def H1 : Prop := ∀ i : ℕ, 1 ≤ i → i = 1 → (prime (i + 1) - prime i - 1) ^ 2 < 4 * prime i
def H2 : Prop := ∀ i : ℕ, 1 ≤ i → i ≠ 1 → (prime (i + 1) - prime i - 1) ^ 2 < 4 * prime i
theorem main : H1 → H2 → OMA.R_oeis_a079098_R1.H2 := by
  intro hA hB i hi
  by_cases h : i = 1
  · exact hA i hi h
  · exact hB i hi h
end OMA.R_oeis_a079098_R1_H2_R1
