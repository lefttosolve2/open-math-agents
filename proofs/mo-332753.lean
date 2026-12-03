import OMAStatements.S_mo_332753

theorem OMA.solution : type_of% @OMA.S_mo_332753.main := by
  constructor
  · intro b c d
    cases b <;> cases c <;> cases d <;> decide
  · decide
