import OMAStatements.S_mse_1669593
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1669593.main := by
  have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / n) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hn : Filter.Tendsto (fun n : ℕ => (6 - (1 / (n : ℝ)) ^ 3) / (3 - (1 / (n : ℝ)) ^ 2 - (1 / (n : ℝ)) ^ 3))
      Filter.atTop (nhds ((6 - 0 ^ 3) / (3 - 0 ^ 2 - 0 ^ 3))) := by
    apply Filter.Tendsto.div
    · exact tendsto_const_nhds.sub (h1.pow 3)
    · exact (tendsto_const_nhds.sub (h1.pow 2)).sub (h1.pow 3)
    · norm_num
  rw [show ((6 : ℝ) - 0 ^ 3) / (3 - 0 ^ 2 - 0 ^ 3) = 2 by norm_num] at hn
  apply hn.congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hne : (n : ℝ) ≠ 0 := by positivity
  have hu : (n : ℝ) * (1 / (n : ℝ)) = 1 := by rw [mul_one_div, div_self hne]
  have hu0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hu1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hn1
  have hA : 3 - (1 / (n : ℝ)) ^ 2 - (1 / (n : ℝ)) ^ 3 ≠ 0 := by
    have := pow_le_one₀ hu0 hu1 (n := 2)
    have := pow_le_one₀ hu0 hu1 (n := 3)
    intro h
    linarith
  have hB : 3 * (n : ℝ) ^ 3 - n - 1 ≠ 0 := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 1))
      (by linarith : (0 : ℝ) ≤ n + 1)
    intro h
    nlinarith
  rw [div_eq_div_iff hA hB]
  linear_combination (3 * ((n : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2 + n * (1 / (n : ℝ)) + 1)
    + 6 * n * (n * (1 / (n : ℝ)) + 1) + (1 / (n : ℝ)) ^ 2) * hu
