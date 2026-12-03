import OMAStatements.S_mo_184898

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x,h⟩
    exact ⟨-x, by linarith [mul_neg a x]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨-k, by ring⟩
