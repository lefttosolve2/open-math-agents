import OMAStatements.S_mse_770981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_770981.main := by
  intro x hx
  have h0 : 0 ≤ x ^ x := Real.rpow_nonneg hx x
  calc Real.sqrt (2 * x ^ x - 1) ≤ Real.sqrt ((x ^ x) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x ^ x - 1)])
    _ = x ^ x := Real.sqrt_sq h0
