import OMAStatements.S_mo_435891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
        map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        if_neg (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
      push_cast
      ring
  · ext n
    cases n with
    | zero => simp
    | succ n =>
      have e : (2 : PowerSeries ℚ) * PowerSeries.X
          * PowerSeries.rescale (4 : ℚ) (PowerSeries.mk fun n => (2 : ℚ) ^ (n ^ 2))
          = PowerSeries.X * (PowerSeries.rescale (4 : ℚ) (PowerSeries.mk fun n => (2 : ℚ) ^ (n ^ 2))
            + PowerSeries.rescale (4 : ℚ) (PowerSeries.mk fun n => (2 : ℚ) ^ (n ^ 2))) := by ring
      have e2 : (2 : ℚ) ^ ((n + 1) ^ 2) = 2 * (4 ^ n * 2 ^ (n ^ 2)) := by
        rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_add, pow_add, pow_mul]
        norm_num
        ring
      rw [e, PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
        map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero,
        e2]
      ring
