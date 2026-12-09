import OMAStatements.S_mse_1706682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1706682.main := by
  intro x
  have h1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hp := Real.exp_pos x
  have hq := Real.exp_pos (-x)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (Real.exp x - Real.exp (-x)) * h1
