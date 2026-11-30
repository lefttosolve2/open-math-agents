import Mathlib

/-!
# Interior points of the positive cone are order units

Nikolaos S. Papageorgiou, Vicenţiu D. Rădulescu and Dušan D. Repovš,
*Positive solutions for a class of singular Dirichlet problems*, Proposition 1.
https://arxiv.org/abs/1909.04872

In an ordered real Banach space, a positive multiple of any interior point
of the closed positive cone dominates an arbitrary vector. The interior-point
hypothesis already supplies nonemptiness of the interior.
-/

namespace OMA.S_arxiv_1909_04872

theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E],
    IsClosed {v : E | 0 ≤ v} → (interior {v : E | 0 ≤ v}).Nonempty →
    ∀ e ∈ interior {v : E | 0 ≤ v}, ∀ u : E,
    ∃ a : ℝ, 0 < a ∧ a • e - u ∈ {v : E | 0 ≤ v} := by
  sorry

end OMA.S_arxiv_1909_04872
