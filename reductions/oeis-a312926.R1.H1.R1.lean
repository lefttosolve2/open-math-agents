import OMAReductions.R_oeis_a312926_R1
import Mathlib

/-! Split at the least n above 10. -/

namespace OMA.R_oeis_a312926_R1_H1_R1

open OMA.S_oeis_a312926
open PowerSeries

def H1 : Prop := ∀ n : ℕ, 10 < n → n = 11 → a n = 2 * a (n - 1) - a (n - 2) - a (n - 4) + 2 * a (n - 5) - a (n - 6) - a (n - 8) + 2 * a (n - 9) - a (n - 10)
def H2 : Prop := ∀ n : ℕ, 10 < n → n ≠ 11 → a n = 2 * a (n - 1) - a (n - 2) - a (n - 4) + 2 * a (n - 5) - a (n - 6) - a (n - 8) + 2 * a (n - 9) - a (n - 10)
theorem main : H1 → H2 → OMA.R_oeis_a312926_R1.H1 := by
  intro hA hB n hn
  by_cases h : n = 11
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a312926_R1_H1_R1
