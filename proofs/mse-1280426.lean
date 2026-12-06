import OMAStatements.S_mse_1280426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1280426.main := by
  intro h
  have h1 := h (-1) 1 (by norm_num)
  norm_num at h1
