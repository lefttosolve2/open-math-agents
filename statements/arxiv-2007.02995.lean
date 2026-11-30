import Mathlib

/-!
# Nonredundancy of five effective surface classes

Samuel Grushevsky and Klaus Hulek, *On the cone of effective surfaces on A̅₃*, Corollary 4.2.
https://arxiv.org/abs/2007.02995

The classes of S_A, S_F, S_D, σ_C₄ and σ_{K₃+1} are expressed in the dual
coordinates given by intersection with the basis L², LM, M² and β₂.
The five rows are those of Proposition 4.1. In these coordinates none of
the five classes is a nonnegative real linear combination of the other four.
-/

namespace OMA.S_arxiv_2007_02995

noncomputable def intersectionVector : Fin 5 → Fin 4 → ℝ :=
  ![![1 / 1152, 0, 0, 1 / 16],
    ![0, 1 / 96, 0, -(1 / 8)],
    ![0, 1 / 48, 1 / 24, -(1 / 8)],
    ![0, 0, 1 / 48, -(1 / 16)],
    ![0, 0, 1 / 4, 1 / 4]]

theorem main : ∀ i : Fin 5,
    ¬ ∃ c : Fin 5 → ℝ, (∀ j, 0 ≤ c j) ∧
      intersectionVector i = ∑ j ∈ Finset.univ.erase i, c j • intersectionVector j := by
  sorry

end OMA.S_arxiv_2007_02995
