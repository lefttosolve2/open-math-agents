import OMAStatements.S_mo_323072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323072.main :=
  fun _ _ _ h => NumberField.abs_discr_ge h
