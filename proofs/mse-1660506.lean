import OMAStatements.S_mse_1660506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1660506.main := by
  rintro ⟨L, hL⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hL.eventually (Metric.ball_mem_nhds L one_pos))
  have h1 : (-1 : ℝ) ^ (2 * N + 2) * ((2 * N + 2 : ℕ) : ℝ) ∈ Metric.ball L 1 := hN _ (by omega)
  have h2 : (-1 : ℝ) ^ (2 * N + 4) * ((2 * N + 4 : ℕ) : ℝ) ∈ Metric.ball L 1 := hN _ (by omega)
  have e1 : (-1 : ℝ) ^ (2 * N + 2) = 1 := by
    rw [pow_add, pow_mul]
    norm_num
  have e2 : (-1 : ℝ) ^ (2 * N + 4) = 1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [e1, Metric.mem_ball, Real.dist_eq] at h1
  rw [e2, Metric.mem_ball, Real.dist_eq] at h2
  push_cast at h1 h2
  rw [abs_lt] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]
