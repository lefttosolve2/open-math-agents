import OMAReductions.R_mo_235733_R1
import Mathlib

-- Step mo-235733.R1.H2: the reduction file already proves this hypothesis as finite_subset_transfer.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_235733_R1.H2 := by
  exact OMA.R_mo_235733_R1.finite_subset_transfer
