import OMAReductions.R_oeis_a094960_R1
import Mathlib
namespace OMA.R_oeis_a094960_R1_H2_R1
def H1 : Prop := ∀ k : ℕ, 500 < k → k = 501 → ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ k % p + (k / p) % p
def H2 : Prop := ∀ k : ℕ, 500 < k → k ≠ 501 → ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ k % p + (k / p) % p
theorem main : H1 → H2 → OMA.R_oeis_a094960_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k = 501
  · exact h1 k hk h
  · exact h2 k hk h
end OMA.R_oeis_a094960_R1_H2_R1
