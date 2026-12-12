import OMAStatements.S_mse_594013
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_594013.main := by
  intro n m l T S
  exact LinearMap.range_le_ker_iff.symm
