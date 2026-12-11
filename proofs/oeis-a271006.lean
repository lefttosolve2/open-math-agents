import OMAStatements.S_oeis_a271006

-- Multiplication by 1 ± X adds or subtracts the preceding coefficient.
-- At degree 11 the recurrence makes the left side zero, unlike the numerator.
open OMA.S_oeis_a271006 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a271006.main) := by
  rintro ⟨-, -, -, r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 11) h
  simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_succ_mul_X, coeff_X,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 11 (by norm_num)]
