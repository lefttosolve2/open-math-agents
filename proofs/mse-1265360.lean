import OMAStatements.S_mse_1265360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1265360.main := by
  intro α A B
  exact Set.compl_subset_compl.symm
