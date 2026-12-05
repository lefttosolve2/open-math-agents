import OMAStatements.S_mo_184898

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨-x, by linear_combination hx⟩
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by ring⟩
