import OMAStatements.S_mo_201549

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_201549.main := by
  decide +kernel
