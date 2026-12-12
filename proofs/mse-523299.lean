import OMAStatements.S_mse_523299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_523299.main := by
  intro n A hz hu
  rw [Matrix.isUnit_iff_isUnit_det] at hu
  rcases hz with ⟨i, h⟩ | ⟨j, h⟩
  · rw [Matrix.det_eq_zero_of_row_eq_zero i h] at hu
    exact not_isUnit_zero hu
  · rw [Matrix.det_eq_zero_of_column_eq_zero j h] at hu
    exact not_isUnit_zero hu
