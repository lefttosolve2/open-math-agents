import OMAStatements.S_mse_2285706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2285706.main := by
  intro f hf x y
  first
    | exact PreconnectedSpace.constant inferInstance hf
    | exact isPreconnected_univ.constant hf.continuousOn (Set.mem_univ x) (Set.mem_univ y)
