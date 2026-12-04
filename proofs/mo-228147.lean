import OMAStatements.S_mo_228147

theorem OMA.solution : type_of% @OMA.S_mo_228147.main := by
  intro K _ r b c x y hr
  constructor
  · intro h
    have hh : r ^ 6 * (y ^ 2 - x ^ 3 - b * x - c) = 0 := by
      linear_combination h
    have hz := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 6 hr)
    linear_combination hz
  · intro h
    linear_combination r ^ 6 * h