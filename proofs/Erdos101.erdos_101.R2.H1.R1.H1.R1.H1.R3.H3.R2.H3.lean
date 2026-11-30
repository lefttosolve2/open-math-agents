import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R3.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R3.H3.R2
-- Credit: @synrize
-- H3 := forall h1 h2 h3 s1 t : R, h3 = (1 - s1) * h1 + s1 * h2 -> t * h3 = s1 * h2
--       -> (1 - t) * h3 = (1 - s1) * h1
--
-- Linear identity: subtract the second equation from the first,
-- `h3 - t * h3 = ((1 - s1) * h1 + s1 * h2) - s1 * h2`, and simplify.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3_H3_R2.H3 := by
  intro h1 h2 h3 s1 t h3eq ht
  linear_combination h3eq - ht
