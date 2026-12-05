import OMAReductions.R_oeis_a248593_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a248593.R1.H2.R1.H2.R1.H1: the reduction file already proves this hypothesis as covered.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a248593_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a248593_R1_H2_R1_H2_R1.covered
