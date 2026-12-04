import OMAStatements.S_mse_1787867
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1787867.main := by
  intro x hc
  rw [Real.cos_two_mul]
  have hd : 2 * Real.cos x ^ 2 - 1 + 1 ≠ 0 := by
    rw [sub_add_cancel]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)
  rw [div_eq_div_iff hd hc]
  ring
