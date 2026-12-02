import OMAStatements.S_mse_242403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_242403.main := by
  intro x h
  have h1 := Real.cos_sq_add_sin_sq (2 * x)
  have hc : Real.cos (2 * x) ^ 2 = 1 - Real.sin (2 * x) ^ 2 := by linarith
  rw [div_pow, hc]
  field_simp
  ring
