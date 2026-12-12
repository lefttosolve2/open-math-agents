import OMAStatements.S_mse_601096
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_601096.main := by
  intro x hx
  have h := Real.log_le_sub_one_of_pos (pow_pos hx 2)
  rw [Real.log_pow] at h
  push_cast at h
  linarith
