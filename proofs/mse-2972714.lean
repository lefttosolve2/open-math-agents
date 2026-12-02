import OMAStatements.S_mse_2972714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2972714.main := by
  intro h
  have h1 := h 2 1 2 (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at h1
  norm_num at h1
