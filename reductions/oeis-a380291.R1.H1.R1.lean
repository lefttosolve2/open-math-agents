import OMAReductions.R_oeis_a380291_R1
import Mathlib

/-! Split at the least prime at or above 7. -/

namespace OMA.R_oeis_a380291_R1_H1_R1

open OMA.S_oeis_a380291
open PowerSeries

def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → p = 7 → ∃ z : ℤ, a p - 1 = ((p : ℚ) ^ 3) * (z : ℚ)
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → p ≠ 7 → ∃ z : ℤ, a p - 1 = ((p : ℚ) ^ 3) * (z : ℚ)
theorem main : H1 → H2 → OMA.R_oeis_a380291_R1.H1 := by
  intro h1 h2 p hp h7
  by_cases h : p = 7
  · exact h1 p hp h7 h
  · exact h2 p hp h7 h
end OMA.R_oeis_a380291_R1_H1_R1
