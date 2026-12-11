import OMAReductions.R_oeis_a249949_R1
import Mathlib
namespace OMA.R_oeis_a249949_R1_H1_R1
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k = 1 → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a249949.a n = k
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → k ≠ 1 → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a249949.a n = k
theorem main : H1 → H2 → OMA.R_oeis_a249949_R1.H1 := by
  intro h1 h2 k hk
  by_cases h : k = 1
  · exact h1 k hk h
  · exact h2 k hk h
end OMA.R_oeis_a249949_R1_H1_R1
