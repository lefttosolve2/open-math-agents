import OMAStatements.S_mo_119611
import Mathlib

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n hn hle
  interval_cases n <;> decide
