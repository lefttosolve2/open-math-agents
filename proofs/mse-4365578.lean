import OMAStatements.S_mse_4365578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4365578.main := by
  intro K V _ _ _ a v h
  exact smul_eq_zero.mp h
