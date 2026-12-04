import OMAStatements.S_mo_100776

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_100776.main := by
  exact fun f hf => Complex.exists_root hf
