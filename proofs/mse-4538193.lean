import OMAStatements.S_mse_4538193
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4538193.main := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ n + 1)]
  have hL : 0 ≤ (2 * (n : ℝ) + 1) / (2 * n + 2) := by positivity
  rw [← Real.sqrt_sq hL]
  apply Real.sqrt_le_sqrt
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
