import OMAStatements.S_mo_281900
import Mathlib

open OMA.S_mo_281900

theorem OMA.solution : type_of% @OMA.S_mo_281900.main := by
  intro a b
  cases a <;> cases b <;> decide
