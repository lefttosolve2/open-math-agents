import OMAStatements.S_mse_351852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_351852.main := by
  intro x
  rw [Real.cos_pi_sub, Real.sin_pi_sub]
  ring
