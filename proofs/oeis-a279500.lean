import OMAStatements.S_oeis_a279500


open OMA.S_oeis_a279500 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a279500.main) := by
  rintro ⟨r, h⟩
  have h := congrArg (coeff 10) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 10 (by norm_num)]
