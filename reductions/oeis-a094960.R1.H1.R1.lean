import OMAReductions.R_oeis_a094960_R1
import Mathlib
namespace OMA.R_oeis_a094960_R1_H1_R1
def H1 : Prop := ∀ k : ℕ, 78 < k → k ≤ 500 → k = 79 → ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ k % p + (k / p) % p
def H2 : Prop := ∀ k : ℕ, 78 < k → k ≤ 500 → k ≠ 79 → ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ k % p + (k / p) % p
theorem main : H1 → H2 → OMA.R_oeis_a094960_R1.H1 := by
  intro h1 h2 k h78 h500
  by_cases h : k = 79
  · exact h1 k h78 h500 h
  · exact h2 k h78 h500 h
end OMA.R_oeis_a094960_R1_H1_R1
