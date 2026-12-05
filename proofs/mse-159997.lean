import OMAStatements.S_mse_159997
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_159997.main := by
  intro n c hc hcn
  have h1 : (5 : ℝ) ≤ c := by exact_mod_cast hc
  have h2 : (c : ℝ) ≤ n := by exact_mod_cast hcn
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ c - 5), mul_nonneg (by linarith : (0 : ℝ) ≤ c - 1) (by linarith : (0 : ℝ) ≤ c - 5)]
