import OMAReductions.R_oeis_a259788_R1
import Mathlib

/-! Split at the least n in the range [24, 300]. -/

namespace OMA.R_oeis_a259788_R1_H1_R1

open OMA.S_oeis_a259788

def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 24 ≤ n → n = 24 → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p
def H2 : Prop := ∀ n : ℕ, n ≤ 300 → 24 ≤ n → n ≠ 24 → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p
theorem main : H1 → H2 → OMA.R_oeis_a259788_R1.H1 := by
  intro h1 h2 n h300 h24
  by_cases h : n = 24
  · exact h1 n h300 h24 h
  · exact h2 n h300 h24 h
end OMA.R_oeis_a259788_R1_H1_R1
