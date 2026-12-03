import OMAStatements.S_mse_596296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_596296.main := by
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h 1 one_pos
  have h1 := hN (2 * N) (by omega) (2 * N + 1) (by omega)
  have e1 : ((-1 : ℝ)) ^ (2 * N) = 1 := by
    rw [pow_mul]
    norm_num
  have e2 : ((-1 : ℝ)) ^ (2 * N + 1) = -1 := by
    rw [pow_succ, e1]
    norm_num
  simp only [Real.dist_eq, e1, e2] at h1
  norm_num at h1
