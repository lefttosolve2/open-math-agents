import OMAStatements.S_mse_736396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_736396.main := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  have ht0 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have htt : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]
