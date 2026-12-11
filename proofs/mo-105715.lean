import OMAStatements.S_mo_105715

theorem OMA.solution : type_of% @OMA.S_mo_105715.main := fun K _ _ f h =>
  have H (z : K) : HasFDerivAt f (0 : K →L[ℝ] K) z := by simpa using ((h z).hasFDerivAt.restrictScalars ℝ)
  is_const_of_fderiv_eq_zero (fun z => (H z).differentiableAt) fun z => (H z).fderiv
