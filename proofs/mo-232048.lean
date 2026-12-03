import OMAStatements.S_mo_232048

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h : y ^ 3 = PowerSeries.X ^ 2 := (sub_eq_zero.mp hy).symm
  have h0 : PowerSeries.constantCoeff y = 0 := by
    have := congrArg PowerSeries.constantCoeff h
    simp at this
    exact this
  obtain ⟨z, hz⟩ : PowerSeries.X ∣ y := PowerSeries.X_dvd_iff.mpr h0
  rw [hz, mul_pow] at h
  have := congrArg (PowerSeries.coeff 2) h
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_self] at this
  simp at this
