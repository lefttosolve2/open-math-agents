import OMAReductions.R_oeis_a020744_R1

-- Step oeis-a020744.R1.H1: hypothesis H1 of reduction oeis-a020744.R1
-- The reduction file already proves this hypothesis as `closedForm`.

theorem OMA.solution : OMA.R_oeis_a020744_R1.H1 := by
  exact OMA.R_oeis_a020744_R1.closedForm
