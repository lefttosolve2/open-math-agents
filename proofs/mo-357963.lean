import OMAStatements.S_mo_357963
import Mathlib

open OMA.S_mo_357963

theorem OMA.solution : type_of% @OMA.S_mo_357963.main := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  intro n h1 h60
  set_option maxRecDepth 4096 in
    interval_cases n <;> decide
