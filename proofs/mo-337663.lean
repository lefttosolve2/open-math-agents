import OMAStatements.S_mo_337663

theorem OMA.solution : type_of% @OMA.S_mo_337663.main := by
  constructor
  · intro x y
    norm_num
  constructor
  · intro x y u v hxy htan
    linarith
  · norm_num