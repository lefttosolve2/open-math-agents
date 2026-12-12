import OMAStatements.S_mse_523625
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_523625.main := by
  have h := Real.arctan_add (x := 2 / 3) (y := 2 / 3) (by norm_num)
  rw [show ((2 : ℝ) / 3 + 2 / 3) / (1 - 2 / 3 * (2 / 3)) = 12 / 5 by norm_num] at h
  rw [← h]
  ring
