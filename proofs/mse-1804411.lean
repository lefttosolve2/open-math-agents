import OMAStatements.S_mse_1804411

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
 theorem OMA.solution : type_of% @OMA.S_mse_1804411.main := by
  decide +kernel
