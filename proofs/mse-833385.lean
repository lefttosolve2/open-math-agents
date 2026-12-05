import OMAStatements.S_mse_833385
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_833385.main := by
  intro C h
  have h1 : C * (3 * C - C ^ 2 - 1) = 1 := by
    have e : C * (3 * C - C ^ 2 - 1) = 3 * C ^ 2 - C - C ^ 3 := by noncomm_ring
    rw [e, ← h]
    abel
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Matrix.isUnit_det_of_right_inverse h1
