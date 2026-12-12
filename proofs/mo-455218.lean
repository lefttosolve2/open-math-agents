import OMAStatements.S_mo_455218

theorem OMA.solution : type_of% @OMA.S_mo_455218.main := by
  intro n hn h3
  interval_cases n <;> decide +kernel
