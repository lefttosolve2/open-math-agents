import OMAReductions.R_oeis_a067191_R1

-- Step oeis-a067191.R1.H2: hypothesis H2 of reduction oeis-a067191.R1
-- Credit: @Stewasev
-- H2 := each of the 16 listed numbers has exactly five Goldbach representations (finite check).

set_option maxRecDepth 1000000 in
theorem OMA.solution : OMA.R_oeis_a067191_R1.H2 := by
  unfold OMA.R_oeis_a067191_R1.H2
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel
