import OMAStatements.S_mse_655010
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_655010.main := by
  intro G _ a b h
  have hc : Commute a b := h
  rw [hc.mul_pow, pow_mul a, pow_orderOf_eq_one, one_pow, one_mul, mul_comm (orderOf a), pow_mul b,
    pow_orderOf_eq_one, one_pow]
