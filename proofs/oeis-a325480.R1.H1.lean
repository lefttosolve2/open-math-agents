import OMAReductions.R_oeis_a325480_R1
import Mathlib
set_option maxHeartbeats 2000000 in

theorem OMA.solution : OMA.R_oeis_a325480_R1.H1 := by
  unfold OMA.R_oeis_a325480_R1.H1 OMA.S_oeis_a325480.terms OMA.S_oeis_a325480.S
  decide +kernel
