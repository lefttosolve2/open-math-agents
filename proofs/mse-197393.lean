import OMAStatements.S_mse_197393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_197393.main := by
  have h := Real.arctan_add_eq_add_pi (x := 2) (y := 3) (by norm_num) (by norm_num)
  rw [show ((2 : ℝ) + 3) / (1 - 2 * 3) = -1 by norm_num, Real.arctan_neg, Real.arctan_one] at h
  rw [add_assoc, h, Real.arctan_one]
  ring
