import OMAStatements.S_mo_340179

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_340179.main := by
  decide +kernel
