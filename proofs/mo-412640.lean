import OMAStatements.S_mo_412640

theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  rw [intervalIntegral.integral_comp_add_left, integral_sin, add_zero, abs_div,
    abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ hL.le
  apply abs_le.mpr
  constructor <;> linarith [Real.neg_one_le_cos x, Real.cos_le_one x,
    Real.neg_one_le_cos (x + L), Real.cos_le_one (x + L)]
