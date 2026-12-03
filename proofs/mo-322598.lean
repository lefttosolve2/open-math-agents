import OMAStatements.S_mo_322598

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (· ≤ x), ?_⟩
  intro x y
  constructor
  · intro h
    have hx : x ∈ Finset.univ.filter (· ≤ x) := by simp
    simpa using h hx
  · intro hxy z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hxy
