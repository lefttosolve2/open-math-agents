import OMAReductions.R_oeis_a369831_R1
-- Step oeis-a369831.R1.H1: hypothesis H1 of reduction oeis-a369831.R1
-- Credit: @ehsanmok
-- Direct kernel computation over the 24 permutations of Fin 4.

theorem OMA.solution : OMA.R_oeis_a369831_R1.H1 := by
  unfold OMA.R_oeis_a369831_R1.H1
  decide +kernel
