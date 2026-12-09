import OMAStatements.S_mse_180560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_180560.main := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (1 / Real.log 2)) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by linarith
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (mul_nonneg hpos.le (by linarith)))]
  rw [div_mul_div_comm, one_mul, mul_comm (Real.log 2)]
  exact one_div_le_one_div_of_le (mul_pos hpos hl2) (mul_le_mul_of_nonneg_left hlog hpos.le)
