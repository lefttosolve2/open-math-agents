import OMAStatements.S_arxiv_1912_10385
import Mathlib

/-!
The number of boxes over `i` is `(width i - previous width i) * rank i`. If `i` has no parent,
`width i = sourceArrows i - rank i`. If its parent is `j`, then
`sourcePaths i = sourceArrows i + sourcePaths j`, so
`width i - width j = sourceArrows i + rank j - rank i`, using `rank j ≤ sourcePaths j` and
`rank i ≤ sourceArrows i + rank j`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10385.main := by
  intro ι _ parent sourceArrows sourcePaths rank h1 h2 h3
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : OMA.S_arxiv_1912_10385.width sourcePaths rank i -
      OMA.S_arxiv_1912_10385.previous parent (OMA.S_arxiv_1912_10385.width sourcePaths rank) i =
      sourceArrows i + OMA.S_arxiv_1912_10385.previous parent rank i - rank i := by
    have e1 := h1 i
    have e2 := h2 i
    have e3 := h3 i
    simp only [OMA.S_arxiv_1912_10385.previous] at e1 e3 ⊢
    revert e1 e3
    cases parent i with
    | none =>
      intro e1 e3
      change sourcePaths i = sourceArrows i + 0 at e1
      change rank i ≤ sourceArrows i + 0 at e3
      change sourcePaths i - rank i - 0 = sourceArrows i + 0 - rank i
      omega
    | some j =>
      intro e1 e3
      change sourcePaths i = sourceArrows i + sourcePaths j at e1
      change rank i ≤ sourceArrows i + rank j at e3
      change sourcePaths i - rank i - (sourcePaths j - rank j) = sourceArrows i + rank j - rank i
      have e4 := h2 j
      omega
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, key, Nat.mul_comm]
