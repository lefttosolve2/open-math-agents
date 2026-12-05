import OMAReductions.R_oeis_a361197_R1
import Mathlib

-- Step oeis-a361197.R1.H1: the reduction file already proves this hypothesis as all_finite_sieves.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a361197_R1.H1 := by
  exact OMA.R_oeis_a361197_R1.all_finite_sieves
