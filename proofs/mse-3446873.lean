import OMAStatements.S_mse_3446873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3446873.main := by
  intro a b ha hb hab
  have h1 : (3 * a + 5) / 4 ≤ Real.sqrt (2 * a ^ 2 + b + 1) := by
    rw [Real.le_sqrt (by linarith) (by positivity)]
    nlinarith [sq_nonneg (a - 1)]
  have h2 : (3 * b + 5) / 4 ≤ Real.sqrt (2 * b ^ 2 + a + 1) := by
    rw [Real.le_sqrt (by linarith) (by positivity)]
    nlinarith [sq_nonneg (b - 1)]
  linarith
