import OMAStatements.S_mo_434913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434913.main :=
  fun _ _ h => zorn_le h
