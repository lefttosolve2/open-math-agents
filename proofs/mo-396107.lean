import OMAStatements.S_mo_396107

open OMA.S_mo_396107

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_396107.main := by
  intro q hq v hv m hm s hs r hr
  fin_cases hq <;> fin_cases hv <;> fin_cases hm <;> fin_cases hs <;> fin_cases hr <;>
    decide +kernel
