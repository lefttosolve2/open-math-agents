import OMAStatements.S_mse_4820155
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4820155.main := by
  intro x
  have hp := Real.sin_sq_add_cos_sq x
  rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul, Real.cos_two_mul]
  linear_combination Real.cos x ^ 2 * hp
