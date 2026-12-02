import OMAStatements.S_mo_100776

theorem OMA.solution : type_of% @OMA.S_mo_100776.main :=
  fun f hf => Complex.exists_root hf
