import OMAStatements.S_mse_1243207
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1243207.main := by
  intro K U V _ _ _ _ _ T u v h
  refine ⟨v - u, ?_, by abel⟩
  rw [LinearMap.mem_ker, map_sub, h, sub_self]
