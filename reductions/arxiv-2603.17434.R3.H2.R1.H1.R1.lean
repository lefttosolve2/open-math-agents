import OMAReductions.R_arxiv_2603_17434_R3_H2_R1
import Mathlib
namespace OMA.R_arxiv_2603_17434_R3_H2_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → IsPrimePow n → n = 2 → (OMA.S_arxiv_2603_17434.setA n).card ≤ 3
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → IsPrimePow n → n ≠ 2 → (OMA.S_arxiv_2603_17434.setA n).card ≤ 3
theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R3_H2_R1.H1 := by
  intro h1 h2 n h1n hnp hpp
  by_cases h : n = 2
  · exact h1 n h1n hnp hpp h
  · exact h2 n h1n hnp hpp h
end OMA.R_arxiv_2603_17434_R3_H2_R1_H1_R1
