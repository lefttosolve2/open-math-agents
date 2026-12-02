import OMAStatements.S_mse_2362387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2362387.main := by
  intro a b c
  simp [Matrix.det_fin_three]
  ring
