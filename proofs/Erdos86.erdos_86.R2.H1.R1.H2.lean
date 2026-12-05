import OMAReductions.R_Erdos86_erdos_86_R2_H1_R1
import Mathlib

-- Step Erdos86.erdos_86.R2.H1.R1.H2: the reduction file already proves this hypothesis as density_bridge.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos86_erdos_86_R2_H1_R1.H2 := by
  exact OMA.R_Erdos86_erdos_86_R2_H1_R1.density_bridge
