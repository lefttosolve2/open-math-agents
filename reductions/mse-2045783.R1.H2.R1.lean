import OMAReductions.R_mse_2045783_R1
import Mathlib

/-! Split at the least squarefree n above 1. -/

namespace OMA.R_mse_2045783_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 1 < n → Squarefree n → n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1) → n = 2 → n.Prime
def H2 : Prop := ∀ n : ℕ, 1 < n → Squarefree n → n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1) → n ≠ 2 → n.Prime
theorem main : H1 → H2 → OMA.R_mse_2045783_R1.H2 := by
  intro h1 h2 n hn hsf hdvd
  by_cases h : n = 2
  · exact h1 n hn hsf hdvd h
  · exact h2 n hn hsf hdvd h
end OMA.R_mse_2045783_R1_H2_R1
