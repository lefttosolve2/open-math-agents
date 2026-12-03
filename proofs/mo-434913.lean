import OMAStatements.S_mo_434913

theorem OMA.solution : type_of% @OMA.S_mo_434913.main := by
  intro α _ h
  obtain ⟨m, hm⟩ := zorn_le h
  exact ⟨m, fun _ hab => hm hab⟩
