import OMAStatements.S_mse_3745241
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3745241.main := by
  intro α hs
  have h := Real.sin_sq_add_cos_sq α
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have e : 1 - (2 * Real.cos α ^ 2 - 1) = 2 * Real.sin α ^ 2 := by linarith
  rw [e]
  field_simp
