import OMAStatements.S_oeis_a365847

open OMA.S_oeis_a365847 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a365847.main := by
  intro A B hA hB
  have hA' : A * (1 - X * A) ^ 4 = (1 + X * A) ^ 4 :=
    mul_left_cancel₀ (X_ne_zero (R := ℚ)) (by rw [← mul_assoc]; exact hA)
  have hD : B ^ 4 * (1 - X * B ^ 4) ^ 4 = (1 + X * B ^ 4) ^ 4 := by grind
  set D := B ^ 4
  have h : (A - D) * (1 - 4 * X * (A + D) + 6 * X ^ 2 * (A ^ 2 + A * D + D ^ 2)
      - 4 * X ^ 3 * (A ^ 3 + A ^ 2 * D + A * D ^ 2 + D ^ 3)
      + X ^ 4 * (A ^ 4 + A ^ 3 * D + A ^ 2 * D ^ 2 + A * D ^ 3 + D ^ 4)
      - 4 * X - 6 * X ^ 2 * (A + D) - 4 * X ^ 3 * (A ^ 2 + A * D + D ^ 2)
      - X ^ 4 * (A ^ 3 + A ^ 2 * D + A * D ^ 2 + D ^ 3)) = 0 := by
    linear_combination hA' - hD
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right fun h0 => by
    simpa using congrArg constantCoeff h0)
