import OMAStatements.S_mse_1024538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1024538.main := by
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp h 1 one_pos
  have h1 := hN (N + 1) (by omega)
  rw [Real.dist_eq, abs_lt] at h1
  push_cast at h1
  nlinarith [h1.2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
