import OMAReductions.R_oeis_a253241_R1
import Mathlib

/-!
# Proof of `oeis-a253241.R1.H1`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_oeis_a253241_R1.H1 := by
  try unfold OMA.R_oeis_a253241_R1.H1 OMA.S_oeis_a253241.reverseDigits OMA.S_oeis_a253241.step
  decide +kernel
