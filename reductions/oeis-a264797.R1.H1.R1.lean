import OMAReductions.R_oeis_a264797_R1
import Mathlib

/-! Split at the least n at or above 8, the maximum lag. -/

namespace OMA.R_oeis_a264797_R1_H1_R1

open OMA.S_oeis_a264797
open PowerSeries

def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n = 8 → (a n : ℚ) = 2 * a (n - 2) - 2 * a (n - 6) + a (n - 8)
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → n ≠ 8 → (a n : ℚ) = 2 * a (n - 2) - 2 * a (n - 6) + a (n - 8)
theorem main : H1 → H2 → OMA.R_oeis_a264797_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 8
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a264797_R1_H1_R1
