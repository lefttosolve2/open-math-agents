import OMAReductions.R_oeis_a306334_R1
import Mathlib

/-! Split at the least n at or above 10. -/

namespace OMA.R_oeis_a306334_R1_H1_R1

open OMA.S_oeis_a306334

def H1 : Prop := ∀ n : ℕ, 10 ≤ n → n = 10 → (a n : ℤ) = 2 * a (n - 1) + 3 * a (n - 2) - 5 * a (n - 3) - a (n - 4) - 2 * a (n - 6) + 3 * a (n - 7) + a (n - 8) - a (n - 9)
def H2 : Prop := ∀ n : ℕ, 10 ≤ n → n ≠ 10 → (a n : ℤ) = 2 * a (n - 1) + 3 * a (n - 2) - 5 * a (n - 3) - a (n - 4) - 2 * a (n - 6) + 3 * a (n - 7) + a (n - 8) - a (n - 9)
theorem main : H1 → H2 → OMA.R_oeis_a306334_R1.H1 := by
  intro hA hB n hn
  by_cases h : n = 10
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a306334_R1_H1_R1
