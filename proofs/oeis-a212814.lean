import OMAStatements.S_oeis_a212814

open OMA.S_oeis_a212814

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a212814.main := by
  decide +kernel
