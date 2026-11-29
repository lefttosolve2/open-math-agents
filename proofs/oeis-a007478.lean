import OMAStatements.S_oeis_a007478
import Mathlib

open OMA.S_oeis_a007478

theorem OMA.solution : type_of% @OMA.S_oeis_a007478.main := by
  intro n hn
  interval_cases n <;> decide
