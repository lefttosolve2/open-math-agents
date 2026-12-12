import OMAStatements.S_mo_396107

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_396107.main := by
  decide +kernel
