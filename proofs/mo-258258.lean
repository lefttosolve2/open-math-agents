import OMAStatements.S_mo_258258

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_258258.main := by
  repeat' constructor <;> decide +kernel
