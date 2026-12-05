import OMAReductions.R_oeis_a164338_R2
import Mathlib

-- Step oeis-a164338.R2.H1: the reduction file already proves this hypothesis as H1_proof.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a164338_R2.H1 := by
  exact OMA.R_oeis_a164338_R2.H1_proof
