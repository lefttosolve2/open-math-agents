import OMAStatements.S_mse_470706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_470706.main := by
  intro z
  constructor
  · have h := norm_add_le (z - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h
  · have h := norm_sub_le z 1
    rw [norm_one] at h
    exact h
