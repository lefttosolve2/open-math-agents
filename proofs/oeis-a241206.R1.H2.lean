import OMAReductions.R_oeis_a241206_R1

-- Step oeis-a241206.R1.H2: hypothesis H2 of reduction oeis-a241206.R1
-- Credit: @josusanmartin
-- A set has at most one greatest element.

theorem OMA.solution : OMA.R_oeis_a241206_R1.H2 := by
  intro n p q hp hq
  exact hp.unique hq
