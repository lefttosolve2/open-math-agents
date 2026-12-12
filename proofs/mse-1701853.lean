import OMAStatements.S_mse_1701853
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1701853.main := by
  intro h
  rw [Metric.uniformContinuous_iff] at h
  obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = 1 / δ + 1 := ⟨_, rfl⟩
  have hδx : δ * x = 1 + δ := by rw [hxdef, mul_add, mul_one_div_cancel hδ.ne', mul_one]
  have hx1 : 1 ≤ x := by
    have := one_div_pos.mpr hδ
    rw [hxdef]
    linarith
  have hdist : dist (x + δ / 2) x < δ := by
    rw [Real.dist_eq, show x + δ / 2 - x = δ / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have hlt : dist ((x + δ / 2) ^ 3) (x ^ 3) < 1 := hd hdist
  rw [Real.dist_eq] at hlt
  have e : (x + δ / 2) ^ 3 - x ^ 3 = 3 / 2 * x * (δ * x) + 3 / 4 * x * δ ^ 2 + δ ^ 3 / 8 := by ring
  have hge : 1 ≤ (x + δ / 2) ^ 3 - x ^ 3 := by
    rw [e, hδx]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x) hδ.le, mul_nonneg (by linarith : (0:ℝ) ≤ x) (sq_nonneg δ), pow_pos hδ 3]
  rw [abs_of_pos (by linarith)] at hlt
  linarith
