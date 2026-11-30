import OMAStatements.S_mo_385374
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385374.main := by
  intro n hn
  interval_cases n <;> decide +kernel
