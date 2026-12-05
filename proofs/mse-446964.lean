import OMAStatements.S_mse_446964
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_446964.main := by
  intro n A B h
  rw [Matrix.det_mul] at h
  exact ⟨isUnit_of_mul_isUnit_left h, isUnit_of_mul_isUnit_right h⟩
