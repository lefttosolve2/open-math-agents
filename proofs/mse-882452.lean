import OMAStatements.S_mse_882452
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_882452.main := by
  intro α _ A B h
  exact Finset.card_union_of_disjoint h
