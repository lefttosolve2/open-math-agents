import OMAStatements.S_arxiv_2604_27615

open Set Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB h
  have hK : IsCompact (J ×ˢ A) := hJ.prod hA
  have hU : IsOpen (flow ⁻¹' Bᶜ) := hB.isClosed.isOpen_compl.preimage hflow
  have hKU : J ×ˢ A ⊆ flow ⁻¹' Bᶜ := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    exact Set.disjoint_left.1 (h t ht) ⟨a, ha, rfl⟩
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ, hδ, fun A' _ hH t ht => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨a, ha, hya⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy hH
  have hd : dist y a < δ := by
    rw [edist_dist] at hya
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).1 hya
  have hmem : (t, y) ∈ thickening δ (J ×ˢ A) := by
    rw [mem_thickening_iff]
    refine ⟨(t, a), ⟨ht, ha⟩, ?_⟩
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ hd
  exact hsub hmem
