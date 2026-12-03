import OMAReductions.R_oeis_a077391_R1

-- Step oeis-a077391.R1.H1: hypothesis H1 of reduction oeis-a077391.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_oeis_a077391_R1.H1 := by
  unfold OMA.R_oeis_a077391_R1.H1
  constructor <;> decide
