import OMAStatements.S_mo_458321

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi hl hh
  constructor
  · intro h
    exact ⟨by linarith, hh, by ring⟩
  · intro h
    have h' := lt_of_not_ge h
    exact ⟨hl, by linarith, by ring⟩
