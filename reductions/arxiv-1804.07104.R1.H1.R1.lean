import OMAReductions.R_arxiv_1804_07104_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_arxiv_1804_07104_R1_H1_R1

def H1 : Prop := ∀ n s : ℕ, 2 ≤ n → s < n → n.Coprime s → n = 2 →
        (2 * n + 1).Prime → (2 * s + 1).Prime → (2 * n + 2 * s + 1).Prime →
        ∃ a : Fin (2 * n) ≃ Fin (2 * n),
          ∀ k : Fin (2 * n), ((a k).val + 1 + ((a (finRotate (2 * n) k)).val + 1)).Prime
def H2 : Prop := ∀ n s : ℕ, 2 ≤ n → s < n → n.Coprime s → n ≠ 2 →
        (2 * n + 1).Prime → (2 * s + 1).Prime → (2 * n + 2 * s + 1).Prime →
        ∃ a : Fin (2 * n) ≃ Fin (2 * n),
          ∀ k : Fin (2 * n), ((a k).val + 1 + ((a (finRotate (2 * n) k)).val + 1)).Prime
theorem main : H1 → H2 → OMA.R_arxiv_1804_07104_R1.H1 := by
  intro hA hB n s h2 hsn hc
  by_cases h : n = 2
  · exact hA n s h2 hsn hc h
  · exact hB n s h2 hsn hc h
end OMA.R_arxiv_1804_07104_R1_H1_R1
