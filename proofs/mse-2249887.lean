import OMAStatements.S_mse_2249887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2249887.main := by
  intro α A B C
  exact Set.union_inter_distrib_left A B C
