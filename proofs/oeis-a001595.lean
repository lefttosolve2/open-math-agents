import OMAStatements.S_oeis_a001595

open OMA.S_oeis_a001595 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a001595.main :=
  have h : mk a * (1 - 2 * (X : ℤ⟦X⟧) + X ^ 3) = 1 - X + X ^ 2 := by
    ext (_ | _ | _ | n) <;> simp [mul_add, mul_sub, ← mul_assoc, pow_succ, two_mul, a, coeff_X, coeff_one]
    ring
  ⟨h, by linear_combination h⟩
