import OMAStatements.S_oeis_a101917

open PowerSeries OMA.S_oeis_a101917 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101917.main) := fun h =>
  absurd (congrArg (coeff 57) h) (by simp [mul_add, series, coeff_mul_X_pow', coeff_succ_mul_X]; decide +kernel)
