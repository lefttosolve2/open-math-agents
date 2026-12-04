import OMAStatements.S_mo_362698
import Mathlib

open OMA.S_mo_362698

theorem OMA.solution : type_of% @OMA.S_mo_362698.main := by
  intro n hn r hr
  interval_cases n <;> interval_cases r <;> decide +kernel
