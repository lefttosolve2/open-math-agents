import OMAStatements.S_mse_1828126
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1828126.main := by
  intro x y z h
  nlinarith [sq_nonneg (y - 3 * x), sq_nonneg (z - 5 * x), sq_nonneg (3 * z - 5 * y), mul_nonneg (sub_nonneg.mpr h) (show (0 : ℝ) ≤ x + 3 * y + 5 * z + 35 by linarith)]
