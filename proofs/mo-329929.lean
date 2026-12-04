import OMAStatements.S_mo_329929

theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun x _ => (M + 1) * x, mul_zero _, ?_, ?_⟩
  · intro x y
    exact ⟨hasDerivAt_const_mul (M + 1), hasDerivAt_const y ((M + 1) * x), zero_mul _⟩
  · rw [intervalIntegral.integral_const, sub_zero, one_smul,
      abs_of_nonneg (add_nonneg hM zero_le_one)]
    exact lt_add_of_pos_right M zero_lt_one
