import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1

-- Credit: @Oceanswave
/-! Direct proof of `opg-triangle-packing-vs-triangle-edge-transversal.R1.H2.R1.H1`: when all
triangles of `G` are pairwise edge-disjoint, the set `T` of all triangles has `|T| ≤ k`, and
deleting one chosen edge from each triangle in `T` destroys every triangle using at most `k ≤ 2k`
edges. -/

open scoped Classical in
theorem OMA.solution : OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1.H1 := by
  intro V _ _ G k _ hP hdisj
  let T : Finset (Finset V) := Finset.univ.filter (fun t => G.IsNClique 3 t)
  have hTk : T.card ≤ k :=
    hP T (fun t ht => (Finset.mem_filter.mp ht).2)
      (fun t ht s hs hne => hdisj t s (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hs).2 hne)
  have hex : ∀ t : {t // t ∈ T}, ∃ e : Sym2 V, ∃ u ∈ t.1, ∃ v ∈ t.1, u ≠ v ∧ e = s(u, v) := by
    rintro ⟨t, ht⟩
    have hcard : 1 < t.card := by have := (Finset.mem_filter.mp ht).2.card_eq; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
    exact ⟨s(u, v), u, hu, v, hv, huv, rfl⟩
  choose f hf using hex
  refine ⟨T.attach.image f, by have := Finset.card_image_le (s := T.attach) (f := f); rw [Finset.card_attach] at this; omega, fun t ht => ?_⟩
  have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.mono (G.deleteEdges_le _)⟩
  obtain ⟨u, hu, v, hv, huv, hft⟩ := hf ⟨t, htT⟩
  have hmem : s(u, v) ∈ T.attach.image f := by
    rw [← hft]
    exact Finset.mem_image_of_mem f (Finset.mem_attach T ⟨t, htT⟩)
  exact (SimpleGraph.deleteEdges_adj.mp
    (ht.isClique (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv)).2 (Finset.mem_coe.mpr hmem)
