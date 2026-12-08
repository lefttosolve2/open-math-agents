import OMAReductions.R_oeis_a179831_R1

-- Step oeis-a179831.R1.H1: hypothesis H1 of reduction oeis-a179831.R1
-- Credit: @jacenre
-- H1 := entry 164 = false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_oeis_a179831_R1.H1 := by
  unfold OMA.R_oeis_a179831_R1.H1
  decide +kernel
