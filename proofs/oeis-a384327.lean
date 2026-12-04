import OMAStatements.S_oeis_a384327
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_oeis_a384327.main := by
  try unfold OMA.S_oeis_a384327.step OMA.S_oeis_a384327.reach OMA.S_oeis_a384327.a
  decide +kernel
