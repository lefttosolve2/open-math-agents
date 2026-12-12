import OMAStatements.S_mo_314219

open OMA.S_mo_314219

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_314219.main := by
  decide +kernel
