import OMAStatements.S_mo_232048

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, h⟩
  have h' : y ^ 3 = PowerSeries.X ^ 2 := (sub_eq_zero.mp h).symm
  have h0 : PowerSeries.constantCoeff y = 0 := by
    have := congrArg PowerSeries.constantCoeff h'
    rw [map_pow, map_pow, PowerSeries.constantCoeff_X, zero_pow two_ne_zero] at this
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  obtain ⟨z, hz⟩ := PowerSeries.X_dvd_iff.mpr h0
  rw [hz, mul_pow] at h'
  have := congrArg (PowerSeries.coeff 2) h'
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_self] at this
  simp at this
