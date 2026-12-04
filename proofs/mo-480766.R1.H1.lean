import OMAReductions.R_mo_480766_R1
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_mo_480766_R1.H1 := by
  try unfold OMA.R_mo_480766_R1.H1
  decide +kernel
