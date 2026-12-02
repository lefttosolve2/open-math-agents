import OMAStatements.S_mo_408581

theorem OMA.solution : type_of% @OMA.S_mo_408581.main := by
  intro k x hk1 hk7 hx
  interval_cases k <;> interval_cases x <;> decide +kernel
