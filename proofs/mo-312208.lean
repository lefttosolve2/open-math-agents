import OMAStatements.S_mo_312208
import Mathlib

open Polynomial OMA.S_mo_312208

theorem OMA.mo312208_res_eq (a b c d e : ℂ) :
    res a b c d e = C 1 * X ^ 3 + C (-c) * X ^ 2 + C (b * d - 4 * a * e) * X
      + C (4 * a * c * e - a * d ^ 2 - b ^ 2 * e) := by
  unfold res
  simp only [map_one, map_neg]
  ring

theorem OMA.mo312208_discr (a b c d e : ℂ) :
    (res a b c d e).discr = c ^ 2 * (b * d - 4 * a * e) ^ 2
      - 4 * (b * d - 4 * a * e) ^ 3 + 4 * c ^ 3 * (4 * a * c * e - a * d ^ 2 - b ^ 2 * e)
      - 27 * (4 * a * c * e - a * d ^ 2 - b ^ 2 * e) ^ 2
      - 18 * c * (b * d - 4 * a * e) * (4 * a * c * e - a * d ^ 2 - b ^ 2 * e) := by
  rw [discr_of_degree_eq_three (by rw [OMA.mo312208_res_eq]; exact degree_cubic one_ne_zero),
    OMA.mo312208_res_eq]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num
  ring

theorem OMA.solution : type_of% @OMA.S_mo_312208.main := by
  intro a r₁ r₂ r₃ r₄
  rw [OMA.mo312208_discr]
  ring
