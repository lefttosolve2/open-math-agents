import OMAStatements.S_mse_2111134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2111134.main := by
  intro α A B
  rw [Set.diff_union_self]
  exact Set.union_eq_left
