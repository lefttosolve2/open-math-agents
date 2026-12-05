import OMAStatements.S_mse_1714212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1714212.main := by
  intro x y z hx hy hz h
  have hs : x * y + y * z + z * x = x * y * z := by
    field_simp at h
    linarith
  have key : 9 * (x * y * z) ≤ (x + y + z) * (x * y + y * z + z * x) := by
    nlinarith [mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (x - z)),
      mul_nonneg hz.le (sq_nonneg (x - y))]
  rw [hs] at key
  have hp : 0 < x * y * z := by positivity
  have h9 : 9 ≤ x + y + z := le_of_mul_le_mul_right (by linarith) hp
  nlinarith [hs, h9]
