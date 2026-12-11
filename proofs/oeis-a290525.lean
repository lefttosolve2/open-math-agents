import OMAStatements.S_oeis_a290525


open OMA.S_oeis_a290525 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290525.main) := by
  rintro ⟨h, r⟩
  have h := congrArg (coeff 7) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 7 (by norm_num)]
