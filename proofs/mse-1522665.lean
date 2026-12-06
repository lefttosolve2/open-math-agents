import OMAStatements.S_mse_1522665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1522665.main := by
  intro s t u v
  have hA := Real.sq_sqrt (show (0 : ℝ) ≤ s ^ 2 + t ^ 2 by positivity)
  have hB := Real.sq_sqrt (show (0 : ℝ) ≤ u ^ 2 + v ^ 2 by positivity)
  have hk : s * u + t * v ≤ Real.sqrt (s ^ 2 + t ^ 2) * Real.sqrt (u ^ 2 + v ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (s * v - t * u)]))
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [hk, hA, hB]
