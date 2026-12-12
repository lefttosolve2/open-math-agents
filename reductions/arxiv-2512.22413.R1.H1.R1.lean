import OMAReductions.R_arxiv_2512_22413_R1
import Mathlib

/-! Split at the least n at or above 2. -/

namespace OMA.R_arxiv_2512_22413_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 60 → n = 2 → ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (n * (n - i) + j).Prime
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 60 → n ≠ 2 → ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (n * (n - i) + j).Prime
theorem main : H1 → H2 → OMA.R_arxiv_2512_22413_R1.H1 := by
  intro hA hB n hn h60
  by_cases h : n = 2
  · exact hA n hn h60 h
  · exact hB n hn h60 h
end OMA.R_arxiv_2512_22413_R1_H1_R1
