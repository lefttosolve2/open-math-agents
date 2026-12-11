import OMAStatements.S_oeis_a283645


open OMA.S_oeis_a283645 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283645.main) := by
  rintro ⟨h, r⟩
  have h := congrArg (coeff 15) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 15 (by norm_num)]
