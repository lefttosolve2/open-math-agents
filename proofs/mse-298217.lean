import OMAStatements.S_mse_298217

open OMA.S_mse_298217

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mse_298217.main := by
  decide
