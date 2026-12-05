import OMAStatements.S_mo_301315
open OMA.S_mo_301315
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  constructor
  · decide +kernel
  · decide +kernel