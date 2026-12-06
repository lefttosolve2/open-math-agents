import OMAStatements.S_mse_1821971
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1821971.main := by
  intro a b c
  simp [Matrix.det_fin_three]
  ring
