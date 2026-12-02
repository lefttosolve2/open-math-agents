import OMAStatements.S_mse_742358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_742358.main := by
  intro x
  have hc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have e6 : Real.cos x ^ 6 = (Real.cos x ^ 2) ^ 3 := by ring
  have e4 : Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 := by ring
  rw [e6, e4, hc]
  ring
