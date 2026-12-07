import OMAStatements.S_mse_2803617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2803617.main := by
  intro x _ hs
  rw [one_div, div_inv_eq_mul, Real.cos_three_mul, eq_div_iff hs]
  linear_combination (-4 * Real.cos x) * Real.sin_sq_add_cos_sq x
