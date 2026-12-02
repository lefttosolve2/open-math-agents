import OMAStatements.S_mo_379712

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_379712.main := by
  intro b c k α z hα
  have hf : OMA.S_mo_379712.f b c k α z =
      C (α - 3) * X ^ 3 + C (α * b + 3 * z - 2 * b) * X ^ 2 + C (α * c + 2 * b * z - c) * X
        + C (α * k + c * z) := by
    simp only [OMA.S_mo_379712.f, OMA.S_mo_379712.P, derivative_add, derivative_X_pow,
      derivative_C_mul_X_pow, derivative_C_mul_X, derivative_C, map_sub, map_add, map_mul,
      map_ofNat, Nat.cast_ofNat]
    ring
  have ha : α - 3 ≠ 0 := sub_ne_zero.mpr hα
  rw [hf, discr_of_degree_eq_three (degree_cubic ha)]
  have c3 : (C (α - 3) * X ^ 3 + C (α * b + 3 * z - 2 * b) * X ^ 2 + C (α * c + 2 * b * z - c) * X
        + C (α * k + c * z)).coeff 3 = α - 3 := by simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  have c2 : (C (α - 3) * X ^ 3 + C (α * b + 3 * z - 2 * b) * X ^ 2 + C (α * c + 2 * b * z - c) * X
        + C (α * k + c * z)).coeff 2 = α * b + 3 * z - 2 * b := by simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  have c1 : (C (α - 3) * X ^ 3 + C (α * b + 3 * z - 2 * b) * X ^ 2 + C (α * c + 2 * b * z - c) * X
        + C (α * k + c * z)).coeff 1 = α * c + 2 * b * z - c := by simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  have c0 : (C (α - 3) * X ^ 3 + C (α * b + 3 * z - 2 * b) * X ^ 2 + C (α * c + 2 * b * z - c) * X
        + C (α * k + c * z)).coeff 0 = α * k + c * z := by simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  rw [c3, c2, c1, c0]
  unfold OMA.S_mo_379712.R
  ring
