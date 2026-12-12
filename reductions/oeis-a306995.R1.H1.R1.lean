import OMAReductions.R_oeis_a306995_R1
import Mathlib

/-! Split at the least admissible prime at or above 5. -/

namespace OMA.R_oeis_a306995_R1_H1_R1

open OMA.S_oeis_a306995

def H1 : Prop := ∀ p : ℕ, Nat.Prime p → 5 ≤ p → p ≤ 35000 → p = 5 → 0 < countPrimes p
def H2 : Prop := ∀ p : ℕ, Nat.Prime p → 5 ≤ p → p ≤ 35000 → p ≠ 5 → 0 < countPrimes p
theorem main : H1 → H2 → OMA.R_oeis_a306995_R1.H1 := by
  intro h1 h2 p hp hlo hhi
  by_cases h : p = 5
  · exact h1 p hp hlo hhi h
  · exact h2 p hp hlo hhi h
end OMA.R_oeis_a306995_R1_H1_R1
