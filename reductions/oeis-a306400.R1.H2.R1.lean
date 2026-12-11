import OMAReductions.R_oeis_a306400_R1
import Mathlib

/-! Split at the least prime above 1000 congruent to 5 mod 6. -/

namespace OMA.R_oeis_a306400_R1_H2_R1

open OMA.S_oeis_a306400

def H1 : Prop := ∀ p : ℕ, 1000 < p → Nat.Prime p → p % 6 = 5 → p = 1013 → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)
def H2 : Prop := ∀ p : ℕ, 1000 < p → Nat.Prime p → p % 6 = 5 → p ≠ 1013 → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)
theorem main : H1 → H2 → OMA.R_oeis_a306400_R1.H2 := by
  intro h1 h2 p h1000 hp h6
  by_cases h : p = 1013
  · exact h1 p h1000 hp h6 h
  · exact h2 p h1000 hp h6 h
end OMA.R_oeis_a306400_R1_H2_R1
