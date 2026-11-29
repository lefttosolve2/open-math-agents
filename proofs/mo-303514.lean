import OMAStatements.S_mo_303514

open OMA.S_mo_303514

theorem OMA.solution : type_of% @OMA.S_mo_303514.main := by
  intro x hx y hy m hm
  interval_cases x <;> interval_cases y <;> interval_cases m <;> decide +kernel
