import OMAStatements.S_mo_228147

theorem OMA.solution : type_of% @OMA.S_mo_228147.main := by
  intro K _ r b c x y hr
  have hr6 : r ^ 6 ≠ 0 := pow_ne_zero 6 hr
  constructor
  · intro h
    apply mul_left_cancel₀ hr6
    linear_combination h
  · intro h
    linear_combination r ^ 6 * h
