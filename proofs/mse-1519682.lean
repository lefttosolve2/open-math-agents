import OMAStatements.S_mse_1519682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1519682.main := by
  intro x y hx hy
  have hu := Real.sq_sqrt (show (0 : ℝ) ≤ x - 1 by linarith)
  have hv := Real.sq_sqrt (show (0 : ℝ) ≤ y - 1 by linarith)
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  nlinarith [sq_nonneg (Real.sqrt (x - 1) * Real.sqrt (y - 1) - 1), hu, hv]
