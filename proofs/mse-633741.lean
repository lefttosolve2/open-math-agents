import OMAStatements.S_mse_633741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_633741.main := by
  intro a b c ha
  exact (Real.rpow_add ha b c).symm
