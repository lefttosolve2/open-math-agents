import OMAStatements.S_mse_337403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_337403.main := by
  refine Summable.of_nonneg_of_le (fun n => Real.log_nonneg ?_) (fun n => ?_)
    (Real.summable_one_div_nat_pow.mpr one_lt_two)
  · have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    linarith
  · have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1 / (n : ℝ) ^ 2)
    linarith
