import OMAReductions.R_arxiv_2510_19508_R1
import Mathlib
namespace OMA.R_arxiv_2510_19508_R1_H2_R1
open OMA.S_arxiv_2510_19508
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → IsAPPTSpectrum n (conjSpectrum n)
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → purity n (conjSpectrum n) = conjValue n
theorem main : H1 → H2 → OMA.R_arxiv_2510_19508_R1.H2 := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩
end OMA.R_arxiv_2510_19508_R1_H2_R1
