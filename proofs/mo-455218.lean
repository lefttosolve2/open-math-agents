import OMAStatements.S_mo_455218

open OMA.S_mo_455218

theorem OMA.solution : type_of% @OMA.S_mo_455218.main := by
  intro n hn hn' w
  interval_cases n <;> revert w <;> decide
