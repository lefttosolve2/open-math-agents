import OMAStatements.S_mo_200678

theorem OMA.solution : type_of% @OMA.S_mo_200678.main := by
  set_option maxRecDepth 100000 in
    decide
