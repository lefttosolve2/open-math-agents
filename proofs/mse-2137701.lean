import OMAStatements.S_mse_2137701
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2137701.main := by
  refine ⟨980, fun x hx1 hx2 => abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x + 2) (by nlinarith [sq_nonneg (x - 3 / 2)] : (0 : ℝ) ≤ x ^ 2 - 3 * x + 14)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 10 - x) (by nlinarith [sq_nonneg (x + 9 / 2)] : (0 : ℝ) ≤ x ^ 2 + 9 * x + 98)]
