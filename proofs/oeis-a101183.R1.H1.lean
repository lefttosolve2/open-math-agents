import OMAReductions.R_oeis_a101183_R1
import Mathlib

-- Step oeis-a101183.R1.H1
-- Credit: @faddat

theorem OMA.solution : OMA.R_oeis_a101183_R1.H1 := by
  unfold OMA.R_oeis_a101183_R1.H1
  intro n h0 h10
  refine ⟨1, one_pos, ?_⟩
  interval_cases n <;> decide
