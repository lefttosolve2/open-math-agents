import OMAReductions.R_oeis_a246826_R1
import Mathlib

-- Step oeis-a246826.R1.H2: the reduction file already proves this hypothesis as h2_true.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a246826_R1.H2 := by
  exact OMA.R_oeis_a246826_R1.h2_true
