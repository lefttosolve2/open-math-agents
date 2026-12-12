import OMAReductions.R_oeis_a078611_R1
import Mathlib

/-! Split at the least prime above 500. -/

namespace OMA.R_oeis_a078611_R1_H2_R1
def H1 : Prop := ∀ p : ℕ, 500 < p → p.Prime → p = 503 → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime
def H2 : Prop := ∀ p : ℕ, 500 < p → p.Prime → p ≠ 503 → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime
theorem main : H1 → H2 → OMA.R_oeis_a078611_R1.H2 := by
  intro h1 h2 p h500 hp
  by_cases h : p = 503
  · exact h1 p h500 hp h
  · exact h2 p h500 hp h
end OMA.R_oeis_a078611_R1_H2_R1
