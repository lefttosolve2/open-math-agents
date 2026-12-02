import OMAStatements.S_mse_4028228
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4028228.main := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have h := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx0.le] at h
  linarith
