import OMAStatements.S_mo_431214
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431214.main := by
  intro a b c l u
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  · simp [smul_eq_mul] <;> ring
  all_goals apply Continuous.intervalIntegrable <;> fun_prop
