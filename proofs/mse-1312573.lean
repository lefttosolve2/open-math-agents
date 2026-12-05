import OMAStatements.S_mse_1312573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1312573.main := by
  intro z hz
  have h := Real.log_le_sub_one_of_pos (show 0 < z / 2 by positivity)
  rw [Real.log_div hz.ne' two_ne_zero] at h
  linarith
