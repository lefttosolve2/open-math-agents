import OMAReductions.R_oeis_a311674_R1
import Mathlib

/-! Split at the least n above 16. -/

namespace OMA.R_oeis_a311674_R1_H2_R1

open OMA.S_oeis_a311674
open PowerSeries

def H1 : Prop := ∀ n : ℕ, 16 < n → n = 17 → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) - a (n - 4) + a (n - 5) + a (n - 9) - a (n - 10) + a (n - 11) - a (n - 12) + a (n - 13) - a (n - 14)
def H2 : Prop := ∀ n : ℕ, 16 < n → n ≠ 17 → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) - a (n - 4) + a (n - 5) + a (n - 9) - a (n - 10) + a (n - 11) - a (n - 12) + a (n - 13) - a (n - 14)
theorem main : H1 → H2 → OMA.R_oeis_a311674_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 17
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a311674_R1_H2_R1
