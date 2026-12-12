import OMAReductions.R_oeis_a303691_R1
import Mathlib

/-! Split at the least admissible prime. -/

namespace OMA.R_oeis_a303691_R1_H1_R1
def H1 : Prop := ∀ p : ℕ, p ≤ 400 → p.Prime → 2 < p → p = 3 → ∃ i j : ℕ, 2 ^ i * 3 ^ j < p ∧ (p - 2 ^ i * 3 ^ j).Prime
def H2 : Prop := ∀ p : ℕ, p ≤ 400 → p.Prime → 2 < p → p ≠ 3 → ∃ i j : ℕ, 2 ^ i * 3 ^ j < p ∧ (p - 2 ^ i * 3 ^ j).Prime
theorem main : H1 → H2 → OMA.R_oeis_a303691_R1.H1 := by
  intro hA hB p h400 hp h2
  by_cases h : p = 3
  · exact hA p h400 hp h2 h
  · exact hB p h400 hp h2 h
end OMA.R_oeis_a303691_R1_H1_R1
