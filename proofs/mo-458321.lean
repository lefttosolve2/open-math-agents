import OMAStatements.S_mo_458321

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi h1 h2
  constructor
  · intro h; refine ⟨by linarith, h2, by ring⟩
  · intro h; push_neg at h; refine ⟨h1, by linarith, by ring⟩
