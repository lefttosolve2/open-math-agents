import OMAStatements.S_mo_39198

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_39198.main := by
  decide +kernel
