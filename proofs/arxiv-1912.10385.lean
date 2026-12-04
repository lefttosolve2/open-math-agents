import OMAStatements.S_arxiv_1912_10385

open OMA.S_arxiv_1912_10385

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10385.main := by
  intro ι _ parent sourceArrows sourcePaths rank hPaths hRank _
  simp only [Boxes, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hWidth : width sourcePaths rank i - previous parent (width sourcePaths rank) i =
      sourceArrows i + previous parent rank i - rank i := by
    have hPath := hPaths i
    cases hParent : parent i with
    | none =>
      simp [previous, hParent] at hPath
      simp [width, previous, hParent, hPath]
    | some j =>
      have hi := hRank i
      have hj := hRank j
      simp [previous, hParent] at hPath
      simp [width, previous, hParent]
      omega
  rw [hWidth, mul_comm]
