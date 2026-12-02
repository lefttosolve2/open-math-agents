import OMAStatements.S_mo_234111

theorem OMA.solution : type_of% @OMA.S_mo_234111.main := by
  constructor
  · decide
  constructor
  · decide
  · intro m hm
    interval_cases m <;> norm_num [OMA.S_mo_234111.a, OMA.S_mo_234111.row]
