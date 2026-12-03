import OMAStatements.S_mse_435751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_435751.main := by
  intro a b c ha
  exact (Real.rpow_add (by linarith) b c).symm
