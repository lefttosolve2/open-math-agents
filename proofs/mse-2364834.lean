import OMAStatements.S_mse_2364834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2364834.main := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
  have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
  have h2 : 1 / (n : ℝ) ≤ 2 / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ hn0 (by positivity)]
    linarith
  linarith
