import OMAStatements.S_mse_2041587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2041587.main := by
  intro n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  rw [show ((n : ℝ) + 1 - 1) = n by ring]
  have h1 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hm : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 := by positivity
  first | rw [div_lt_div_iff₀ h1 h2] | rw [div_lt_div_iff h1 h2]
  nlinarith [sq_nonneg (n : ℝ), hn']
