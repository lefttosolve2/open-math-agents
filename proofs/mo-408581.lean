import OMAStatements.S_mo_408581

open OMA.S_mo_408581

theorem OMA.solution : type_of% @OMA.S_mo_408581.main := by
  intro k x hk hk' hx
  interval_cases k <;> interval_cases x <;> decide +kernel
