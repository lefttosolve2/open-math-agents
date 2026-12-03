import OMAStatements.S_mse_2778879
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2778879.main := by
  intro n hn
  have h0 : 0 < Real.log n := Real.log_pos hn
  rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n)]
  congr 1
  ring
