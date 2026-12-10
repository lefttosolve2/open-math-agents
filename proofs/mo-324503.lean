import OMAStatements.S_mo_324503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324503.main := by
  intro n h1 h2
  interval_cases n <;> decide +kernel
