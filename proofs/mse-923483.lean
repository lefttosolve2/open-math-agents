import OMAStatements.S_mse_923483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_923483.main := by
  intro h
  obtain ⟨x, hx⟩ := h 0
  have hx' : (3 : ℝ) ^ x = 0 := hx
  have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) x
  linarith
