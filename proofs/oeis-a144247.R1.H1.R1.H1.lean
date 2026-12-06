import OMAReductions.R_oeis_a144247_R1_H1_R1
import Mathlib

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a144247_R1_H1_R1.H1 := by
  intro k hlow hhigh _ _ _
  interval_cases k <;> decide +kernel
