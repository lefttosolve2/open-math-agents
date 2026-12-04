import OMAStatements.S_mo_435891
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n => rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul]; simp [Nat.factorial_succ, mul_comm]
  · rw [two_mul, add_mul]
    ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n =>
      simp [coeff_succ_X_mul, coeff_rescale]
      rw [show (n+1)^2 = n^2 + 2*n + 1 by ring, pow_add (2 : ℚ) (n^2+2*n) 1, pow_add (2 : ℚ) (n^2) (2*n), pow_mul (2 : ℚ) 2 n]
      norm_num <;> ring
