import OMAReductions.R_oeis_a299439_R1
import Mathlib

-- Step oeis-a299439.R1.H1: 4354 is represented at itself.
-- Credit: @nerd27dk
-- Witness: 4352 ones, then 4 and 1452; product = sum = 5808.

open OMA.S_oeis_a299439

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a299439_R1.H1 := by
  show Represents 4354 4354
  refine ⟨fun j => if j.val < 4352 then 1 else if j.val = 4352 then 4 else 1452, by decide, by decide⟩
