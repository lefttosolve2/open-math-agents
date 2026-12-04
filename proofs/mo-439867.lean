import OMAStatements.S_mo_439867

theorem OMA.solution : type_of% @OMA.S_mo_439867.main := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
