import OMAReductions.R_oeis_a263977_R1
import Mathlib

/-! Split at the least positive even k. -/

namespace OMA.R_oeis_a263977_R1_H1_R1
def H1 : Prop := ∀ k : ℕ, k ≤ 300 → 0 < k → Even k → k = 2 → ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime
def H2 : Prop := ∀ k : ℕ, k ≤ 300 → 0 < k → Even k → k ≠ 2 → ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime
theorem main : H1 → H2 → OMA.R_oeis_a263977_R1.H1 := by
  intro h1 h2 k h300 hk hev
  by_cases h : k = 2
  · exact h1 k h300 hk hev h
  · exact h2 k h300 hk hev h
end OMA.R_oeis_a263977_R1_H1_R1
