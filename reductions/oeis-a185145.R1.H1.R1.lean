import OMAReductions.R_oeis_a185145_R1
import Mathlib

/-! Split at the least n. -/

namespace OMA.R_oeis_a185145_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 1 ≤ n → n = 1 → ∃ s : ℕ,
    (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime
def H2 : Prop := ∀ n : ℕ, n ≤ 200 → 1 ≤ n → n ≠ 1 → ∃ s : ℕ,
    (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime
theorem main : H1 → H2 → OMA.R_oeis_a185145_R1.H1 := by
  intro h1 h2 n h200 h1n
  by_cases h : n = 1
  · exact h1 n h200 h1n h
  · exact h2 n h200 h1n h
end OMA.R_oeis_a185145_R1_H1_R1
