import OMAStatements.S_mo_347840

theorem OMA.solution : type_of% @OMA.S_mo_347840.main := by
  have h : ¬ DiscreteTopology ℝ := by
    intro hd
    have hopen : IsOpen ({0} : Set ℝ) := isOpen_discrete _
    exact not_isOpen_singleton (0 : ℝ) hopen
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, h, h, ContinuousMap.id ℝ, ?_⟩
  intro X _ _ _ K hK
  exact hK
