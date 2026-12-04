import OMAStatements.S_mo_134218

theorem OMA.solution : type_of% @OMA.S_mo_134218.main := by
  refine ⟨?_, continuous_abs, not_differentiableAt_abs_zero⟩
  intro x
  rw [abs_abs]
  exact le_mul_of_one_le_left (abs_nonneg x) (Real.one_le_exp (abs_nonneg x))
