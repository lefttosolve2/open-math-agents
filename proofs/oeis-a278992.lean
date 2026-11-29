import OMAStatements.S_oeis_a278992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a278992.main := by
  intro n h5 h19
  interval_cases n <;> decide
