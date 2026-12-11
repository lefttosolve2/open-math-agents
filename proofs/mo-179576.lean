import OMAStatements.S_mo_179576

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179576.main) := fun h => by
  obtain ⟨g, hg, -⟩ := h Circle Circle 1 (show CompactSpace _ by infer_instance) .univ Filter.univ_mem .univ isCompact_univ
  exact hg trivial
