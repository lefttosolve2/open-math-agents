import OMAStatements.S_mo_91718

theorem OMA.solution : type_of% @OMA.S_mo_91718.main := by
  intro f g hf hg
  exact hf.mul hg
