import OMAStatements.S_mo_396775

theorem OMA.solution : type_of% @OMA.S_mo_396775.main := by
  intro x y hx hy
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy, max_eq_right hxy,
      abs_of_nonpos (by linarith [Real.log_le_log hx hxy] : Real.log x - Real.log y ≤ 0), neg_neg,
      Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
  · rw [min_eq_right hxy, max_eq_left hxy,
      abs_of_nonneg (by linarith [Real.log_le_log hy hxy] : 0 ≤ Real.log x - Real.log y),
      Real.exp_neg, Real.exp_sub, Real.exp_log hx, Real.exp_log hy, inv_div]
