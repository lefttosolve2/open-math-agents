import OMAStatements.S_mse_751108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_751108.main := by
  intro a b c d ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1 hca hs
  rcases le_total d b with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hca) (by linarith : (0 : ℝ) ≤ 1 + d), mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ 1 - c)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a + b - c - d) hd0, mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ c + d)]
