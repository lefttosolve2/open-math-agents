import OMAStatements.S_mse_3913377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3913377.main := by
  intro x y z hx hy hz
  rw [ge_iff_le, le_div_iff₀ (by positivity)]
  have h1 : 2 * x ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (x - 1)]
  have h2 : 2 * y ≤ y ^ 2 + 1 := by nlinarith [sq_nonneg (y - 1)]
  have h3 : 2 * z ≤ z ^ 2 + 1 := by nlinarith [sq_nonneg (z - 1)]
  calc 8 * (x * y * z) = (2 * x) * (2 * y) * (2 * z) := by ring
    _ ≤ (x ^ 2 + 1) * (y ^ 2 + 1) * (z ^ 2 + 1) := by gcongr
