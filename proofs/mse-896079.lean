import OMAStatements.S_mse_896079
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_896079.main := by
  intro a b c x y z h1 h2
  by_contra h
  push_neg at h
  have hby : 2 * b * y = a * x + c * z := by linarith
  have h3 : 4 * (a * c) * (x * z) ≤ (2 * b * y) ^ 2 := by
    rw [hby]
    nlinarith [sq_nonneg (a * x - c * z)]
  have hac : 0 < a * c := by nlinarith [sq_nonneg b]
  nlinarith [mul_nonneg (le_of_lt h2) (sq_nonneg y), mul_pos hac h]
