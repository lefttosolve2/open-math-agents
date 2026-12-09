import OMAStatements.S_mse_2456054
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2456054.main := by
  intro P Q R
  simp only [Matrix.det_fin_two, Matrix.add_apply]
  ring
