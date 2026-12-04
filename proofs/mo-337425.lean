import OMAStatements.S_mo_337425

theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  have h1 : ∫ x in -Real.pi..Real.pi, Real.sin x ^ 2 = Real.pi := by
    rw [integral_sin_sq]
    simp
  have hpi := Real.pi_gt_three
  refine ⟨?_, by nlinarith⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, h1]
  ring
