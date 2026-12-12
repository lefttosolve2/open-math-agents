import OMAReductions.R_oeis_a087952_R1
import Mathlib

/-! Split at the least n above 1. -/

namespace OMA.R_oeis_a087952_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n ≤ 250 → 1 < n → n = 2 → ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2
def H2 : Prop := ∀ n : ℕ, n ≤ 250 → 1 < n → n ≠ 2 → ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2
theorem main : H1 → H2 → OMA.R_oeis_a087952_R1.H1 := by
  intro hA hB n h250 h1
  by_cases h : n = 2
  · exact hA n h250 h1 h
  · exact hB n h250 h1 h
end OMA.R_oeis_a087952_R1_H1_R1
