import OMAStatements.S_mo_357570
import Mathlib

open OMA.S_mo_357570 in
theorem OMA.solution : type_of% @OMA.S_mo_357570.main := by
  have h := integral_gaussian 1
  simpa using h
