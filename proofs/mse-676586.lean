import OMAStatements.S_mse_676586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_676586.main := by
  intro n
  simp [Matrix.det_fin_three]
  ring
