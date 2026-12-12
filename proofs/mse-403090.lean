import OMAStatements.S_mse_403090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_403090.main := by
  intro n hn
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have h3 : (n : ℝ) + 1 ≤ ((n : ℝ) / 2) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hn') (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have h2 : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) / 2 := by
    calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (((n : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt h3
      _ = (n : ℝ) / 2 := Real.sqrt_sq (by linarith)
  linarith
