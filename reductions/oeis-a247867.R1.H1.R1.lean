import OMAReductions.R_oeis_a247867_R1
import Mathlib

/-! Split at the least twin-prime base at or above 5. -/

namespace OMA.R_oeis_a247867_R1_H1_R1

open OMA.S_oeis_a247867

def H1 : Prop := ∀ k : ℕ, k ≤ 1000 → k.Prime → (k + 2).Prime → 5 ≤ k → k = 5 → ∃ p : ℕ, p.Prime ∧ k ^ 3 ≤ p ^ 2 ∧ p ^ 2 ≤ k ^ 2 * (k + 2)
def H2 : Prop := ∀ k : ℕ, k ≤ 1000 → k.Prime → (k + 2).Prime → 5 ≤ k → k ≠ 5 → ∃ p : ℕ, p.Prime ∧ k ^ 3 ≤ p ^ 2 ∧ p ^ 2 ≤ k ^ 2 * (k + 2)
theorem main : H1 → H2 → OMA.R_oeis_a247867_R1.H1 := by
  intro h1 h2 k h1000 hkp hk2 h5
  by_cases h : k = 5
  · exact h1 k h1000 hkp hk2 h5 h
  · exact h2 k h1000 hkp hk2 h5 h
end OMA.R_oeis_a247867_R1_H1_R1
