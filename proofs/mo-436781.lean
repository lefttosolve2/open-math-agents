import OMAStatements.S_mo_436781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436781.main := by
  intro α _ h
  exact zorn_le h
