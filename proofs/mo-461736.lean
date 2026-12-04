import OMAStatements.S_mo_461736

theorem OMA.solution : type_of% @OMA.S_mo_461736.main := by
  intro K _ _ x y B hy hcurve
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  rw [div_pow, div_eq_iff (pow_ne_zero 2 h2y)]
  constructor
  · intro h
    linear_combination (-1 : K) * h + (-12 * x : K) * hcurve
  · intro h
    linear_combination (-1 : K) * h + (-12 * x : K) * hcurve
