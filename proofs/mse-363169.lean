import OMAStatements.S_mse_363169
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_363169.main := by
  intro x y hy h
  by_contra hc
  push_neg at hc
  have h1 : x < y - 1 / 2 := by
    by_contra h2
    push_neg at h2
    nlinarith [sq_nonneg (x - y), mul_nonneg (show (0 : ℝ) ≤ x - y + 1 / 2 by linarith) hy]
  nlinarith
