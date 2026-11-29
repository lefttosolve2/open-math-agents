import OMAStatements.S_oeis_a299275
import Mathlib

open OMA.S_oeis_a299275

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299275.main := by
  intro n hn
  interval_cases n <;> decide +kernel