import OMAStatements.S_mse_2827530
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2827530.main := by
  have hg : Filter.Tendsto (fun n : ℕ => ((2 : ℝ) / 3) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply pow_nonneg
    apply div_nonneg <;> linarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (0 : ℝ) ≤ n / (2 * n - 1) := div_nonneg (by linarith) (by linarith)
    have hle : (n : ℝ) / (2 * n - 1) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact pow_le_pow_left₀ h0 hle n
