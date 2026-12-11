import OMAStatements.S_mse_576009
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_576009.main := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have hev := h1.eventually (gt_mem_nhds (show (1 : ℝ) < 3 / 2 by norm_num))
  have hge : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ (n : ℝ) ^ (1 / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))
  · filter_upwards [hge] with n hn
    exact pow_nonneg (by linarith) n
  · filter_upwards [hge, hev] with n hn hn2
    first | exact pow_le_pow_left₀ (by linarith) (by linarith) n | exact pow_le_pow_left (by linarith) (by linarith) n
