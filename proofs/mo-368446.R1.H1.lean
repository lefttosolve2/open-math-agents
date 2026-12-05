import OMAReductions.R_mo_368446_R1
import Mathlib

-- Step mo-368446.R1.H1: the reduction file already proves this hypothesis as first_hypothesis.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_368446_R1.H1 := by
  exact OMA.R_mo_368446_R1.first_hypothesis
