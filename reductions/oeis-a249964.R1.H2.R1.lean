import OMAReductions.R_oeis_a249964_R1
import Mathlib

/-! Split at the least n above 10. -/

namespace OMA.R_oeis_a249964_R1_H2_R1

open OMA.S_oeis_a249964
open PowerSeries

def H1 : Prop := ∀ n : ℕ, 10 < n → n = 11 → (a n : ℤ) = 10 * a (n - 1) - 45 * a (n - 2) + 120 * a (n - 3) - 210 * a (n - 4) + 252 * a (n - 5) - 210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n - 8) + 10 * a (n - 9) - a (n - 10)
def H2 : Prop := ∀ n : ℕ, 10 < n → n ≠ 11 → (a n : ℤ) = 10 * a (n - 1) - 45 * a (n - 2) + 120 * a (n - 3) - 210 * a (n - 4) + 252 * a (n - 5) - 210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n - 8) + 10 * a (n - 9) - a (n - 10)
theorem main : H1 → H2 → OMA.R_oeis_a249964_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 11
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a249964_R1_H2_R1
