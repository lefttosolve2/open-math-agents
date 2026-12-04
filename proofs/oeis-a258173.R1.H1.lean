import OMAReductions.R_oeis_a258173_R1

-- Step oeis-a258173.R1.H1: hypothesis H1 of reduction oeis-a258173.R1
-- a 0 = walk 0 0 false = 1 by the first equation of walk.

theorem OMA.solution : OMA.R_oeis_a258173_R1.H1 := by
  show OMA.S_oeis_a258173.a 0 = 1
  simp [OMA.S_oeis_a258173.a, OMA.S_oeis_a258173.walk]
