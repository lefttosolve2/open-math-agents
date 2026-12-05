import OMAReductions.R_oeis_a383580_R2
import Mathlib

-- Step oeis-a383580.R2.H1: the reduction file already proves this hypothesis as lower_half_proved.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a383580_R2.H1 := by
  exact OMA.R_oeis_a383580_R2.lower_half_proved
