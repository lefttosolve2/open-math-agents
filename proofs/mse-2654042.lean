import OMAStatements.S_mse_2654042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2654042.main := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have e : (x + 1) / x - 1 = 1 / x := by rw [div_sub_one hx0.ne', add_sub_cancel_left]
  linarith
