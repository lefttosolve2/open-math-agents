import OMAStatements.S_mse_2573754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2573754.main := by
  have hr : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have hl : ∀ n : ℕ, 3 ≤ n → 1 ≤ Real.log n := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have he : Real.exp 1 ≤ n := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact Real.one_le_rpow (hl n hn) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have h1 := hl n hn
    exact Real.rpow_le_rpow (by linarith) (Real.log_le_self (by positivity)) (by positivity)
