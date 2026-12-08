import OMAStatements.S_mse_625167
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_625167.main := by
  refine Summable.of_nonneg_of_le (fun n => by linarith [Real.cos_le_one (1 / (n : ℝ))]) (fun n => ?_)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).div_const 2)
  have h := @Real.one_sub_sq_div_two_le_cos (1 / (n : ℝ))
  rw [one_div_pow] at h
  linarith
