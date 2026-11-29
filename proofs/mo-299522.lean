import OMAStatements.S_mo_299522

open OMA.S_mo_299522

theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
  intro n m t
  constructor
  · intro E hE
    rw [graphSearch, Finset.mem_filter, Finset.mem_powersetCard] at hE
    exact ⟨hE.1.2, fun e he => (Finset.mem_filter.mp (hE.1.1 he)).2, hE.2⟩
  · intro G _ hG hT
    have hf : SimpleGraph.fromEdgeSet (G.edgeFinset : Set (Sym2 (Fin n))) = G := by
      rw [G.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    rw [graphSearch, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.not_isDiag_of_mem_edgeFinset he⟩,
      hG⟩, ?_⟩
    intro v
    have hcl :
        (SimpleGraph.fromEdgeSet (G.edgeFinset : Set (Sym2 (Fin n)))).cliqueFinset 3 =
          G.cliqueFinset 3 := by
      ext s
      simp only [SimpleGraph.mem_cliqueFinset_iff, hf]
    simpa only [containingTriangles, hcl] using hT v
