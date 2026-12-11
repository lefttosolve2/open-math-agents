import OMAStatements.S_mse_1049137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1049137.main := by
  intro A B
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_one]
  ring
