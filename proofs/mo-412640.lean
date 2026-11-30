import OMAStatements.S_mo_412640

theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  have hi : (∫ y : ℝ in 0..L, Real.sin (x + y)) = Real.cos x - Real.cos (x + L) := by
    rw [intervalIntegral.integral_comp_add_left]
    simp [integral_sin]
  rw [hi, abs_div, abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ (le_of_lt hL)
  apply abs_le.mpr
  constructor <;> nlinarith [Real.neg_one_le_cos x, Real.cos_le_one x,
    Real.neg_one_le_cos (x + L), Real.cos_le_one (x + L)]