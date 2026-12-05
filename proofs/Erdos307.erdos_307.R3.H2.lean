import OMAReductions.R_Erdos307_erdos_307_R3
import Mathlib

-- Step Erdos307.erdos_307.R3.H2: the reduction file already proves this hypothesis as bounded_denominator_gap.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos307_erdos_307_R3.H2 := by
  exact OMA.R_Erdos307_erdos_307_R3.bounded_denominator_gap
