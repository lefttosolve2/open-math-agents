import OMAStatements.S_mse_3159742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3159742.main := by
  have h := (tendsto_rpow_div_mul_add 1 (1 / 2) 0 (by norm_num)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  refine h.congr (fun n => ?_)
  show (2 * (n : ℝ)) ^ ((1 : ℝ) / (1 / 2 * (2 * (n : ℝ)) + 0)) = (2 * (n : ℝ)) ^ ((1 : ℝ) / n)
  congr 1
  ring
