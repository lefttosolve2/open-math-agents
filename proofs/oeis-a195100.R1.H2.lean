import OMAReductions.R_oeis_a195100_R1
import Mathlib

-- Step oeis-a195100.R1.H2: the reduction file already proves this hypothesis as bridge.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a195100_R1.H2 := by
  exact OMA.R_oeis_a195100_R1.bridge
