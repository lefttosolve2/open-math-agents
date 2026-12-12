import OMAReductions.R_oeis_a235709_R1
import Mathlib

/-! Split at the least prime above 7. -/

namespace OMA.R_oeis_a235709_R1_H1_R1

open OMA.S_oeis_a235709

def H1 : Prop := ∀ p : ℕ, p ≤ 700 → Nat.Prime p → 7 < p → p = 11 → ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p
def H2 : Prop := ∀ p : ℕ, p ≤ 700 → Nat.Prime p → 7 < p → p ≠ 11 → ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p
theorem main : H1 → H2 → OMA.R_oeis_a235709_R1.H1 := by
  intro h1 h2 p h700 hp h7
  by_cases h : p = 11
  · exact h1 p h700 hp h7 h
  · exact h2 p h700 hp h7 h
end OMA.R_oeis_a235709_R1_H1_R1
