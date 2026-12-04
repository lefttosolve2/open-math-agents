import OMAStatements.S_mo_322598

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (· ≤ x), fun x y => ?_⟩
  constructor
  · intro h
    have hx : x ∈ Finset.univ.filter (· ≤ x) := by simp
    exact (Finset.mem_filter.mp (h hx)).2
  · intro hxy z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact le_trans hz hxy
