import OMAStatements.S_mo_179591

theorem OMA.solution : type_of% @OMA.S_mo_179591.main := by
  intro E M _ _ _ _ _ _ _ p ε _ hcompact r hr
  have hbounded := hcompact.totallyBounded.subset subset_closure
  obtain ⟨centers, hsub, hfin, hcover⟩ :=
    hbounded.exists_subset (Metric.dist_mem_uniformity hr)
  exact ⟨centers, hfin, hsub, hcover⟩
