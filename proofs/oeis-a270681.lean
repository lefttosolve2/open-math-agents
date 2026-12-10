import OMAStatements.S_oeis_a270681

-- Multiplication by 1 ± X adds or subtracts the preceding coefficient.
-- At degree 6 the recurrence makes the left side zero, unlike the numerator.
open OMA.S_oeis_a270681 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270681.main) := by
  rintro ⟨-, -, -, r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 6) h
  simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_succ_mul_X,
    ← map_ofNat (C : ℚ →+* _)] at h
  linarith [r 6 (by norm_num)]
