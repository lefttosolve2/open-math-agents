import OMAStatements.S_mo_396775

theorem OMA.solution : type_of% @OMA.S_mo_396775.main := by
  intro x y hx hy
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hlog), neg_neg, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
  · rw [min_eq_right hyx, max_eq_left hyx]
    have hlog : Real.log y ≤ Real.log x := Real.log_le_log hy hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hlog), neg_sub, Real.exp_sub, Real.exp_log hy, Real.exp_log hx]
