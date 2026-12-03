import OMAStatements.S_mse_2027044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2027044.main := by
  intro a b n ha hb hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hp1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
  exact Real.rpow_add_le_add_rpow ha hb hp0 hp1
