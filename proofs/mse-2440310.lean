import OMAStatements.S_mse_2440310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2440310.main := by
  have he := Real.exp_one_lt_d9
  have hp := Real.pi_gt_d4
  have hs : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]
  nlinarith
