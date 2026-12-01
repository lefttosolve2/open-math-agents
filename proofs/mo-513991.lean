import OMAStatements.S_mo_513991
import Mathlib

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_513991.main := by
  intro k hk hl
  interval_cases k <;> decide +kernel
