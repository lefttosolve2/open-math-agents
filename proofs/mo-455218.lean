import OMAStatements.S_mo_455218
import Mathlib

open OMA.S_mo_455218 in
theorem OMA.solution : type_of% @OMA.S_mo_455218.main := by
  intro n h1 h2
  interval_cases n <;> decide
