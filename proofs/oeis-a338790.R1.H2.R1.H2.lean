import OMAReductions.R_oeis_a338790_R1_H2_R1
import Mathlib

-- Step oeis-a338790.R1.H2.R1.H2: the reduction file already proves this hypothesis as proved_H2.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R1.H2 := by
  exact OMA.R_oeis_a338790_R1_H2_R1.proved_H2
