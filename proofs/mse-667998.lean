import OMAStatements.S_mse_667998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_667998.main := by
  intro n x hx
  have h1 := Real.sum_le_exp_of_nonneg hx.le (n + 2)
  rw [Finset.sum_range_succ _ (n + 1)] at h1
  have h2 : 0 < x ^ (n + 1) / ((n + 1).factorial : ℝ) := by positivity
  linarith
