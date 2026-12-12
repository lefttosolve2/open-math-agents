import OMAReductions.R_oeis_a306996_R1
import Mathlib

/-! Split at the least prime above 30000. -/

namespace OMA.R_oeis_a306996_R1_H2_R1

open OMA.S_oeis_a306996

def H1 : Prop := ∀ p : ℕ, Nat.Prime p → 30000 < p → p = 30011 → 0 < countPrimes p
def H2 : Prop := ∀ p : ℕ, Nat.Prime p → 30000 < p → p ≠ 30011 → 0 < countPrimes p
theorem main : H1 → H2 → OMA.R_oeis_a306996_R1.H2 := by
  intro h1 h2 p hp h30000
  by_cases h : p = 30011
  · exact h1 p hp h30000 h
  · exact h2 p hp h30000 h
end OMA.R_oeis_a306996_R1_H2_R1
