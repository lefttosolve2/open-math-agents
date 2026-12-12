import OMAReductions.R_oeis_a247867_R1
import Mathlib

/-! Split at the least twin-prime base above 1000. -/

namespace OMA.R_oeis_a247867_R1_H2_R1

open OMA.S_oeis_a247867

def H1 : Prop := ∀ k : ℕ, 1000 < k → k.Prime → (k + 2).Prime → 5 ≤ k → k = 1019 → ∃ p : ℕ, p.Prime ∧ k ^ 3 ≤ p ^ 2 ∧ p ^ 2 ≤ k ^ 2 * (k + 2)
def H2 : Prop := ∀ k : ℕ, 1000 < k → k.Prime → (k + 2).Prime → 5 ≤ k → k ≠ 1019 → ∃ p : ℕ, p.Prime ∧ k ^ 3 ≤ p ^ 2 ∧ p ^ 2 ≤ k ^ 2 * (k + 2)
theorem main : H1 → H2 → OMA.R_oeis_a247867_R1.H2 := by
  intro hA hB k h1000 hkp hk2 h5
  by_cases h : k = 1019
  · exact hA k h1000 hkp hk2 h5 h
  · exact hB k h1000 hkp hk2 h5 h
end OMA.R_oeis_a247867_R1_H2_R1
