import OMAStatements.S_mo_209368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209368.main := by
  intro n h1 h2
  interval_cases n <;> decide +kernel
