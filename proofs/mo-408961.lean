import OMAStatements.S_mo_408961

theorem OMA.solution : type_of% @OMA.S_mo_408961.main := fun _ _ _ _ _ _ _ _ _ _ _ h =>
  h.trans (by gcongr; apply le_max_left)
