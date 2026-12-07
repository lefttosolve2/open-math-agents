import OMAStatements.S_mse_135234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_135234.main := by
  rw [Metric.uniformContinuous_iff]
  push_neg
  refine ⟨1, one_pos, fun δ hδ => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / δ + 1 := ⟨_, rfl⟩
  have hyδ : y * δ = 1 + δ := by rw [hy, add_mul, one_div_mul_cancel hδ.ne', one_mul]
  have hy1 : 1 ≤ y := by
    have := one_div_pos.mpr hδ
    linarith
  have hy3 : y ≤ y ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ y) (by linarith : (0 : ℝ) ≤ y - 1))
      (by linarith : (0 : ℝ) ≤ y + 1)]
  have key : (y + δ / 2) ^ 4 - y ^ 4 = 2 * y ^ 3 * δ + (6 * y ^ 2 * (δ / 2) ^ 2 + 4 * y * (δ / 2) ^ 3 + (δ / 2) ^ 4) := by
    ring
  have hR : 0 ≤ 6 * y ^ 2 * (δ / 2) ^ 2 + 4 * y * (δ / 2) ^ 3 + (δ / 2) ^ 4 := by
    have hy0 : 0 ≤ y := by linarith
    nlinarith [mul_nonneg hy0 (pow_nonneg hδ.le 3), mul_nonneg (sq_nonneg y) (sq_nonneg δ), pow_nonneg hδ.le 4]
  refine ⟨y + δ / 2, y, ?_, ?_⟩
  · show dist (y + δ / 2) y < δ
    rw [Real.dist_eq, show y + δ / 2 - y = δ / 2 by ring, abs_of_pos (by positivity)]
    linarith
  · show 1 ≤ dist ((y + δ / 2) ^ 4) (y ^ 4)
    rw [Real.dist_eq]
    refine le_trans ?_ (le_abs_self _)
    rw [key]
    nlinarith [mul_le_mul_of_nonneg_right hy3 hδ.le, hyδ, hR]
