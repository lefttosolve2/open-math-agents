import OMAStatements.S_arxiv_2610_01915

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_01915.main := by
  intro V _ _ H hereditary
  ext x
  constructor
  · intro hx
    have hfin : ({y ∈ H | y ≤ x} : Set V).Finite := Set.toFinite _
    obtain ⟨m, hm_mem, hm_min⟩ := hfin.exists_minimal ⟨x, hx, le_rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨m, hm_mem.1, ?_⟩, hm_mem.2⟩
    intro z hz hzm
    exact hm_min ⟨hz, hzm.trans hm_mem.2⟩ hzm
  · intro hx
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
    exact hereditary hv v.2.prop
