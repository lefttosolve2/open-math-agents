import OMAReductions.R_oeis_a303691_R1
import Mathlib

/-! Split at the least prime above 400. -/

namespace OMA.R_oeis_a303691_R1_H2_R1
def H1 : Prop := ∀ p : ℕ, 400 < p → p.Prime → 2 < p → p = 401 → ∃ i j : ℕ, 2 ^ i * 3 ^ j < p ∧ (p - 2 ^ i * 3 ^ j).Prime
def H2 : Prop := ∀ p : ℕ, 400 < p → p.Prime → 2 < p → p ≠ 401 → ∃ i j : ℕ, 2 ^ i * 3 ^ j < p ∧ (p - 2 ^ i * 3 ^ j).Prime
theorem main : H1 → H2 → OMA.R_oeis_a303691_R1.H2 := by
  intro hA hB p h400 hp hgt
  by_cases h : p = 401
  · exact hA p h400 hp hgt h
  · exact hB p h400 hp hgt h
end OMA.R_oeis_a303691_R1_H2_R1
