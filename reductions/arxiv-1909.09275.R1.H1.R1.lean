import OMAReductions.R_arxiv_1909_09275_R1
import Mathlib
namespace OMA.R_arxiv_1909_09275_R1_H1_R1
open OMA.S_arxiv_1909_09275
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n = 3 → ∃ (γ : ℝ → Pt n) (L : ℝ), IsKGeod n (2 * n) γ L
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n ≠ 3 → ∃ (γ : ℝ → Pt n) (L : ℝ), IsKGeod n (2 * n) γ L
theorem main : H1 → H2 → OMA.R_arxiv_1909_09275_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 3
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_arxiv_1909_09275_R1_H1_R1
