import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R4.H3.R1.H3.R3.H1: the reduction file already proves this hypothesis as small_prime_bound.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R3.H1 := by
  exact OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R3.small_prime_bound
