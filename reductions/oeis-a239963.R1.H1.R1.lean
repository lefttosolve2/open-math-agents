import OMAReductions.R_oeis_a239963_R1
import Mathlib

/-! Split at the least prime above 3. -/

namespace OMA.R_oeis_a239963_R1_H1_R1

open OMA.S_oeis_a239963

def H1 : Prop := ∀ p : ℕ, Nat.Prime p → 3 < p → p ≤ 3000 → p = 5 →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p
def H2 : Prop := ∀ p : ℕ, Nat.Prime p → 3 < p → p ≤ 3000 → p ≠ 5 →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p
theorem main : H1 → H2 → OMA.R_oeis_a239963_R1.H1 := by
  intro h1 h2 p hp h3 h3000
  by_cases h : p = 5
  · exact h1 p hp h3 h3000 h
  · exact h2 p hp h3 h3000 h
end OMA.R_oeis_a239963_R1_H1_R1
