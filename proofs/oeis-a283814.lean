import OMAStatements.S_oeis_a283814

open OMA.S_oeis_a283814

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a283814.main := by
  intro k hk
  have hlo := (Finset.mem_Icc.mp hk).1
  have hhi := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> decide
