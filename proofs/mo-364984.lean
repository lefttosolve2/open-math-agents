import OMAStatements.S_mo_364984

theorem OMA.solution : type_of% @OMA.S_mo_364984.main := by
  intro x y z
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨z, ?_, ?_, rfl⟩ <;> linarith
  · rintro ⟨t, rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩
