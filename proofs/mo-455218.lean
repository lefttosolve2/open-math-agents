import OMAStatements.S_mo_455218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455218.main := by
  intro n h1 h3
  interval_cases n <;> decide +kernel
