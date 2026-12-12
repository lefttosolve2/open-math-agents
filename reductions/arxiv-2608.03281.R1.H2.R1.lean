import OMAReductions.R_arxiv_2608_03281_R1
import Mathlib

/-! Split at the least n at or above 28. -/

namespace OMA.R_arxiv_2608_03281_R1_H2_R1

open OMA.S_arxiv_2608_03281

def H1 : Prop := ∀ (n : ℕ) (a b c a' b' c' : YoungDiagram), 28 ≤ n → n = 28 →
          IsMaximizer n a b c → IsMaximizer n a' b' c' →
          SameUpToSymmetry a b c a' b' c'
def H2 : Prop := ∀ (n : ℕ) (a b c a' b' c' : YoungDiagram), 28 ≤ n → n ≠ 28 →
          IsMaximizer n a b c → IsMaximizer n a' b' c' →
          SameUpToSymmetry a b c a' b' c'
theorem main : H1 → H2 → OMA.R_arxiv_2608_03281_R1.H2 := by
  intro hA hB n a b c a' b' c' h28 hm1 hm2
  by_cases h : n = 28
  · exact hA n a b c a' b' c' h28 h hm1 hm2
  · exact hB n a b c a' b' c' h28 h hm1 hm2
end OMA.R_arxiv_2608_03281_R1_H2_R1
