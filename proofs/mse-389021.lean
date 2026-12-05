import OMAStatements.S_mse_389021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_389021.main := by
  intro n A _
  exact (Matrix.transpose_nonsing_inv A).symm
