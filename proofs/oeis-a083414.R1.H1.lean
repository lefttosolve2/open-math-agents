import OMAReductions.R_oeis_a083414_R1
import Mathlib
set_option maxHeartbeats 2000000 in

theorem OMA.solution : OMA.R_oeis_a083414_R1.H1 := by
  unfold OMA.R_oeis_a083414_R1.H1
  decide +kernel
