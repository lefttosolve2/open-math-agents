import OMAStatements.S_mo_435891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    rcases n with _ | m
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), Nat.factorial_succ]
      push_cast
      ring
  · have h2 : (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) := (map_ofNat PowerSeries.C 2).symm
    ext n
    rcases n with _ | m
    · rw [h2, mul_comm (PowerSeries.C (2 : ℚ)) PowerSeries.X, mul_assoc,
        PowerSeries.coeff_zero_X_mul]
      simp
    · rw [h2, mul_comm (PowerSeries.C (2 : ℚ)) PowerSeries.X, mul_assoc,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
        PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        if_neg (Nat.succ_ne_zero m), sub_zero]
      have h4 : (4 : ℚ) = 2 ^ 2 := by norm_num
      rw [h4, ← pow_mul, ← pow_add, ← pow_succ']
      congr 1
      ring
