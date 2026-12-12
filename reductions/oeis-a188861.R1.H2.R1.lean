import OMAReductions.R_oeis_a188861_R1
import Mathlib

/-! Split at the least n at or above 2. -/

namespace OMA.R_oeis_a188861_R1_H2_R1

open OMA.S_oeis_a188861

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n = 2 → a n = 27 * n - 13
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 2 → a n = 27 * n - 13
theorem main : H1 → H2 → OMA.R_oeis_a188861_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 2
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a188861_R1_H2_R1
