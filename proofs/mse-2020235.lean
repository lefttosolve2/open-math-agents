import OMAStatements.S_mse_2020235
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2020235.main := by
  intro α a b c d h
  exact Set.pair_eq_pair_iff.1 h
