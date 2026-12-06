import OMAStatements.S_mse_1829335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1829335.main := by
  refine squeeze_zero_norm (a := fun n : ℕ => 4 / (3 * (n : ℝ))) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * n)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith [Real.abs_sin_le_one ((n : ℝ) ^ 2)]
  · simpa only [div_mul_eq_div_div] using tendsto_const_div_atTop_nhds_zero_nat (4 / 3 : ℝ)
