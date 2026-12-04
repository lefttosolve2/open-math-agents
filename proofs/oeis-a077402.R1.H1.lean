import OMAReductions.R_oeis_a077402_R1
import Mathlib
set_option maxHeartbeats 2000000 in

theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 := by
  unfold OMA.R_oeis_a077402_R1.H1 OMA.S_oeis_a077402.revAdd3 OMA.S_oeis_a077402.isPalBase3
  decide +kernel
