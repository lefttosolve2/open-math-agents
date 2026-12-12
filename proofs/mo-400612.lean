import OMAStatements.S_mo_400612

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m _ _ _ d
  by_contra! h
  interval_cases n <;> interval_cases m <;> norm_num at d
