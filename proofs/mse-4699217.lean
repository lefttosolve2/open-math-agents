import OMAStatements.S_mse_4699217
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4699217.main := by
  intro A i j hij h hu
  have h0 := Matrix.det_zero_of_row_eq hij h
  have h1 := (Matrix.isUnit_iff_isUnit_det A).1 hu
  rw [h0] at h1
  exact not_isUnit_zero h1
