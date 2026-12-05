import OMAStatements.S_mse_2891280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2891280.main := by
  intro n A B _ _ h
  rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, h]
