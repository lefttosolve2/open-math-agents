import OMAStatements.S_mse_307956
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_307956.main := by
  intro a
  constructor
  · intro h
    have h3 := h 3
    nlinarith
  · intro ha x
    by_contra hx
    push_neg at hx
    have ht : 0 < -(a + 4) := by linarith
    nlinarith [mul_nonneg ht.le hx, sq_nonneg ((a + 4) * x - a),
      mul_pos (by linarith : (0 : ℝ) < -a - 6) (by linarith : (0 : ℝ) < 4 - a)]
