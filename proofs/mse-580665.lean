import OMAStatements.S_mse_580665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_580665.main := by
  have hb : ∀ n : ℕ, 1 ≤ n → 0 ≤ ((n : ℝ) - 1) / (2 * n + 2) ∧ ((n : ℝ) - 1) / (2 * n + 2) ≤ 1 / 2 := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : (0 : ℝ) < 2 * n + 2 := by positivity
    constructor
    · exact div_nonneg (by linarith) hd.le
    · rw [div_le_iff₀ hd]
      linarith
  refine squeeze_zero' ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact pow_nonneg (hb n hn).1 n
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact pow_le_pow_left₀ (hb n hn).1 (hb n hn).2 n
