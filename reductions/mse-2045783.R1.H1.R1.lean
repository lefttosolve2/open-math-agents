import OMAReductions.R_mse_2045783_R1
import Mathlib

/-! Split at the least non-squarefree n above 1. -/

namespace OMA.R_mse_2045783_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ Squarefree n → n = 4 → ¬ n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1)
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ Squarefree n → n ≠ 4 → ¬ n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1)
theorem main : H1 → H2 → OMA.R_mse_2045783_R1.H1 := by
  intro h1 h2 n hn hns
  by_cases h : n = 4
  · exact h1 n hn hns h
  · exact h2 n hn hns h
end OMA.R_mse_2045783_R1_H1_R1
