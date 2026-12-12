import OMAReductions.R_oeis_a223682_R1
import Mathlib

/-! Split at the least n above 9. -/

namespace OMA.R_oeis_a223682_R1_H2_R1

open OMA.S_oeis_a223682
open PowerSeries Finset

def H1 : Prop := ∀ n : ℕ, 9 < n → n = 10 → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9)
def H2 : Prop := ∀ n : ℕ, 9 < n → n ≠ 10 → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9)
theorem main : H1 → H2 → OMA.R_oeis_a223682_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 10
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a223682_R1_H2_R1
