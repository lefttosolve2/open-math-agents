import OMAStatements.S_mo_322598

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (· ≤ x), fun x y => ?_⟩
  constructor
  · intro h
    have hx : x ∈ Finset.univ.filter (· ≤ x) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩
    exact (Finset.mem_filter.mp (h hx)).2
  · intro hxy z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans hxy⟩
