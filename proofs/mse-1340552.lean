import OMAStatements.S_mse_1340552
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1340552.main := by
  intro h
  rw [Metric.uniformContinuousOn_iff] at h
  obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hx : (0 : ℝ) ≤ 1 / δ := div_nonneg zero_le_one hδ.le
  have hy : (0 : ℝ) ≤ 1 / δ + δ / 2 := by linarith
  have hdist : dist (1 / δ) (1 / δ + δ / 2) < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have h3 := hd (1 / δ) hx (1 / δ + δ / 2) hy hdist
  have h4 : |(1 / δ) ^ 2 - (1 / δ + δ / 2) ^ 2| < 1 := by
    rw [← Real.dist_eq]
    exact h3
  have key : (1 / δ + δ / 2) ^ 2 - (1 / δ) ^ 2 = 1 + δ ^ 2 / 4 := by
    have h5 : 1 / δ * δ = 1 := one_div_mul_cancel hδ0
    linear_combination h5
  rw [abs_sub_comm, key, abs_of_pos (by positivity)] at h4
  nlinarith [sq_nonneg δ]
