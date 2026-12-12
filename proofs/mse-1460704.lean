import OMAStatements.S_mse_1460704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1460704.main := by
  refine Filter.tendsto_atBot_mono' Filter.atTop ?_ (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  show (n : ℝ) - (n : ℝ) ^ 2 ≤ -(n : ℝ)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 2)]
