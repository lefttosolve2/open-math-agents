import OMAStatements.S_mo_435891
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul]
      simp only [map_sub, coeff_mk, coeff_one]
      simp
      push_cast [Nat.factorial_succ]
      ring
  · ext n
    cases n with
    | zero => simp [mul_assoc]
    | succ n =>
      rw [mul_assoc, show (2 : PowerSeries ℚ) = C (2 : ℚ) from (map_ofNat C 2).symm, coeff_C_mul,
        coeff_succ_X_mul, coeff_rescale]
      simp only [map_sub, coeff_mk, coeff_one]
      simp
      rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_add, pow_add, pow_mul]
      norm_num
      ring
