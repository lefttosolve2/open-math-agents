import OMAStatements.S_mo_340179

open OMA.S_mo_340179

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_340179.main := by
  unfold countD delta
  decide +kernel
