import OMAStatements.S_mse_213788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_213788.main := by
  intro x hc hd
  have h := Real.sin_sq_add_cos_sq x
  rw [div_eq_div_iff hc hd]
  linear_combination (-1 : ℝ) * h
