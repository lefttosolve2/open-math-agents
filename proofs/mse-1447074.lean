import OMAStatements.S_mse_1447074
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1447074.main := by
  intro c hc
  have hu := Real.sq_sqrt (show (0 : ℝ) ≤ c - 1 by linarith)
  have hv := Real.sq_sqrt (show (0 : ℝ) ≤ c + 1 by linarith)
  have hw := Real.sq_sqrt (show (0 : ℝ) ≤ c by linarith)
  have hs : (Real.sqrt (c - 1) + Real.sqrt (c + 1)) ^ 2 ≤ (2 * Real.sqrt c) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (c - 1) - Real.sqrt (c + 1))]
  have := abs_le_of_sq_le_sq hs (by positivity)
  linarith [le_abs_self (Real.sqrt (c - 1) + Real.sqrt (c + 1))]
