import OMAStatements.S_mse_578322
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_578322.main := by
  intro x y z L
  simp [Matrix.det_fin_three]
  ring
