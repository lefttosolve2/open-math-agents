import OMAReductions.R_oeis_a267230_R1
import Mathlib

/-! Split at the least n above 1. -/

namespace OMA.R_oeis_a267230_R1_H2_R1

open OMA.S_oeis_a267230
open PowerSeries

def H1 : Prop := ∀ n : ℕ, 1 < n → n = 2 → (a n : ℚ) = (-45 * 2 ^ n - 40 * 3 ^ n - 45 * 4 ^ n - 72 * 5 ^ n + 557 * 6 ^ n + 5 * 2 ^ (1 + n) * 3 ^ n * n - 72) / 360
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≠ 2 → (a n : ℚ) = (-45 * 2 ^ n - 40 * 3 ^ n - 45 * 4 ^ n - 72 * 5 ^ n + 557 * 6 ^ n + 5 * 2 ^ (1 + n) * 3 ^ n * n - 72) / 360
theorem main : H1 → H2 → OMA.R_oeis_a267230_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 2
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a267230_R1_H2_R1
