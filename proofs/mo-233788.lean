import OMAStatements.S_mo_233788

theorem OMA.solution : type_of% @OMA.S_mo_233788.main := fun X K _ _ _ _ ι hι f =>
  let ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hι.isOpen_range.isClosed_compl f
  ⟨g, fun ξ => by rw [← hg]; rfl⟩
