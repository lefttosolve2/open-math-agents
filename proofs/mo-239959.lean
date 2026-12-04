import OMAStatements.S_mo_239959

theorem OMA.solution : type_of% @OMA.S_mo_239959.main := by
  intros; first | decide +kernel | (interval_cases n <;> decide +kernel) | (interval_cases k <;> decide +kernel) | (interval_cases N <;> decide +kernel)
