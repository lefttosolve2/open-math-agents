import OMAStatements.S_mse_3838183
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3838183.main := by
  intro x hx
  have h : x ^ 2 + 3 * x + 1 / x - 15 / 4 = (x - 1 / 2) ^ 2 * (x + 4) / x := by
    field_simp
    ring
  have h0 : 0 ≤ (x - 1 / 2) ^ 2 * (x + 4) / x := div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hx.le
  linarith
