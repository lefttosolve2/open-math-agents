import OMAStatements.S_mse_777753
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_777753.main := by
  intro x h
  rw [div_eq_one_iff_eq h]
  have hc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have h4 : Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 := by ring
  rw [h4, hc]
  ring
