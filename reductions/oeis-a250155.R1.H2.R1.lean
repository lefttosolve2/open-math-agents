import OMAReductions.R_oeis_a250155_R1
import Mathlib

/-! Split at the least n at or above 8. -/

namespace OMA.R_oeis_a250155_R1_H2_R1

open OMA.S_oeis_a250155
open PowerSeries

def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n = 8 → (a n : ℚ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → n ≠ 8 → (a n : ℚ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)
theorem main : H1 → H2 → OMA.R_oeis_a250155_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 8
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a250155_R1_H2_R1
