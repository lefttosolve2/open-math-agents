import OMAReductions.R_arxiv_1810_06660_R1_H1_R1

-- Step arxiv-1810.06660.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-1810.06660.R1.H1.R1
-- Credit: @ryanchard
-- The k edges at any vertex form a k-clique in the line graph, so its chromatic number is at
-- least k; hence it equals k exactly when the line graph is k-colorable.

open SimpleGraph

theorem OMA.solution : OMA.R_arxiv_1810_06660_R1_H1_R1.H2 := by
  intro n k ℓ μ G _ hG hk hkn _ _ _ _ _
  constructor
  · intro h
    exact chromaticNumber_le_iff_colorable.mp h.le
  · intro hc
    refine le_antisymm (chromaticNumber_le_iff_colorable.mpr hc) ?_
    have hn : 0 < n := by omega
    let v : Fin n := ⟨0, hn⟩
    let f : G.neighborFinset v → G.edgeSet := fun w =>
      ⟨s(v, w.1), (G.mem_neighborFinset v w.1).mp w.2⟩
    refine le_chromaticNumber_of_pairwise_adj (ι := G.neighborFinset v) ?_ f ?_
    · rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_neighborFinset_eq_degree,
        hG.regular.degree_eq v]
    · intro a b hab
      rw [lineGraph_adj_iff_exists]
      refine ⟨?_, v, by simp [f], by simp [f]⟩
      intro h
      apply hab
      have h2 : s(v, a.1) = s(v, b.1) := congrArg Subtype.val h
      rw [Sym2.congr_right] at h2
      exact Subtype.ext h2
