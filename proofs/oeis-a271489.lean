import OMAStatements.S_oeis_a271489

open OMA.S_oeis_a271489 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a271489.main) := fun ⟨r, h⟩ => by
  apply_fun coeff 13 at h
  simp [mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat C,
    -eq_intCast] at h
  linarith [r 13 (by norm_num)]
