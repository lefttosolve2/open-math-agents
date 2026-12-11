import OMAStatements.S_oeis_a101918

open PowerSeries OMA.S_oeis_a101918 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101918.main) := fun h =>
  absurd (congrArg (coeff 73) h) (by simp [mul_add, series, coeff_mul_X_pow', coeff_succ_mul_X, coeff_X_pow]; decide +kernel)
