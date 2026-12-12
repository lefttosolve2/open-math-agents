import OMAStatements.S_mse_3191887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3191887.main := by
  intro α s h
  exact Set.countable_iUnion h
