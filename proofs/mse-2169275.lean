import OMAStatements.S_mse_2169275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2169275.main := by
  intro x hx
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := Real.add_one_le_exp (Real.log 2 * x)
  have h2 := Real.log_two_gt_d9
  rcases le_or_gt x 0 with h | h
  · have := Real.exp_pos (Real.log 2 * x)
    linarith
  · nlinarith [mul_pos (sub_pos.mpr h2) h]
