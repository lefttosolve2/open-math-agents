import OMAReductions.R_oeis_a123371_R1
import Mathlib

/-! Split at the least n in the range. -/

namespace OMA.R_oeis_a123371_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 4 → n = 1 → ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * n - 1)).Prime
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 4 → n ≠ 1 → ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * n - 1)).Prime
theorem main : H1 → H2 → OMA.R_oeis_a123371_R1.H1 := by
  intro h1 h2 n hn h4
  by_cases h : n = 1
  · exact h1 n hn h4 h
  · exact h2 n hn h4 h
end OMA.R_oeis_a123371_R1_H1_R1
