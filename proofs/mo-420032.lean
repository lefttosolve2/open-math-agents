import OMAStatements.S_mo_420032
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420032.main := by
  intro m n f h
  exact Fintype.exists_ne_map_eq_of_card_lt f (by simpa using h)
