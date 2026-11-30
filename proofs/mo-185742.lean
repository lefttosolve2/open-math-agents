import OMAStatements.S_mo_185742

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_185742.main := by
  constructor <;> decide +kernel
