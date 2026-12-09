import OMAStatements.S_mse_4828224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4828224.main := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ))
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) ^ 2 + 2 := by positivity
  have e : (2 * (n : ℝ) ^ 2 + 5 * n) / ((n : ℝ) ^ 2 + 2) - 2 = (5 * n - 4) / ((n : ℝ) ^ 2 + 2) := by
    rw [eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  rw [Real.norm_eq_abs, e, abs_of_nonneg (div_nonneg (by linarith) hd.le), div_le_div_iff₀ hd (by linarith)]
  nlinarith
