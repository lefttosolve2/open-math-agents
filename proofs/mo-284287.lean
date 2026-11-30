import OMAStatements.S_mo_284287

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_284287.main := by
  decide +kernel
