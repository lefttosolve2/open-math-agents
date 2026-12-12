import OMAReductions.R_oeis_a223204_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a223204_R1_H2_R1

open OMA.S_oeis_a223204
open PowerSeries Finset

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → (a n : ℝ) = (3 * 2 ^ (-1 - (n : ℤ)) * ((9 - Real.sqrt 73) ^ n * (3 + Real.sqrt 73) + (-3 + Real.sqrt 73) * (9 + Real.sqrt 73) ^ n)) / Real.sqrt 73
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → (a n : ℝ) = (3 * 2 ^ (-1 - (n : ℤ)) * ((9 - Real.sqrt 73) ^ n * (3 + Real.sqrt 73) + (-3 + Real.sqrt 73) * (9 + Real.sqrt 73) ^ n)) / Real.sqrt 73
theorem main : H1 → H2 → OMA.R_oeis_a223204_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 1
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a223204_R1_H2_R1
