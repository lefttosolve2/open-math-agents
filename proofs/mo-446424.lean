import OMAStatements.S_mo_446424

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_446424.main := by
  decide +kernel
