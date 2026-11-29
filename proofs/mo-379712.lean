import OMAStatements.S_mo_379712
import Mathlib

open Polynomial OMA.S_mo_379712

theorem OMA.mo379712_f_eq (b c k α z : ℂ) :
    f b c k α z = C (α - 3) * X ^ 3 + C (α * b - 2 * b + 3 * z) * X ^ 2
      + C (α * c + 2 * b * z - c) * X + C (α * k + c * z) := by
  unfold f P
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    zero_mul, zero_add, map_sub, map_add, map_mul, mul_one]
  simp only [map_ofNat, Nat.cast_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_379712.main := by
  intro b c k α z hα
  have h3 : α - 3 ≠ 0 := sub_ne_zero.mpr hα
  rw [discr_of_degree_eq_three (by rw [OMA.mo379712_f_eq]; exact degree_cubic h3),
    OMA.mo379712_f_eq]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  simp only [R]
  norm_num
  ring
