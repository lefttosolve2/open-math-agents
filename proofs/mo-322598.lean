import OMAStatements.S_mo_322598

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (· ≤ x), ?_⟩
  intro x y
  constructor
  · intro h
    have hx : x ∈ Finset.univ.filter (· ≤ x) := by simp
    exact (Finset.mem_filter.mp (h hx)).2
  · intro h z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hz).2 h⟩