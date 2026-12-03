import OMAStatements.S_mo_458564

theorem OMA.solution : type_of% @OMA.S_mo_458564.main := by
  intro R _ _ I
  obtain ⟨e, he, h⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  exact ⟨e, he, h⟩
