import OMAReductions.R_oeis_a307213_R1
import Mathlib

/-! Split at the least j above 300. -/

namespace OMA.R_oeis_a307213_R1_H2_R1
def H1 : Prop := ∀ j : ℕ, 300 < j → j = 301 → ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a307213.start j ≤ p ∧ p < OMA.S_oeis_a307213.start j + (j + 3)
def H2 : Prop := ∀ j : ℕ, 300 < j → j ≠ 301 → ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a307213.start j ≤ p ∧ p < OMA.S_oeis_a307213.start j + (j + 3)
theorem main : H1 → H2 → OMA.R_oeis_a307213_R1.H2 := by
  intro hA hB j hj
  by_cases h : j = 301
  · exact hA j hj h
  · exact hB j hj h
end OMA.R_oeis_a307213_R1_H2_R1
