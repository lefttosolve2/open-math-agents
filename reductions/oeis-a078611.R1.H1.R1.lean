import OMAReductions.R_oeis_a078611_R1
import Mathlib

/-! Split at the least prime above 3. -/

namespace OMA.R_oeis_a078611_R1_H1_R1
def H1 : Prop := ∀ p : ℕ, p.Prime → 3 < p → p ≤ 500 → p = 5 → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime
def H2 : Prop := ∀ p : ℕ, p.Prime → 3 < p → p ≤ 500 → p ≠ 5 → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime
theorem main : H1 → H2 → OMA.R_oeis_a078611_R1.H1 := by
  intro h1 h2 p hp h3 h500
  by_cases h : p = 5
  · exact h1 p hp h3 h500 h
  · exact h2 p hp h3 h500 h
end OMA.R_oeis_a078611_R1_H1_R1
