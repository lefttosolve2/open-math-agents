import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R2

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R2
-- Credit: @synrize
-- H3 := for all h1 h2 h3 s1 t : R, h3 = (1 - s1) * h1 + s1 * h2 -> t * h3 = s1 * h2 -> (1 - t) * h3 = (1 - s1) * h1
--
-- Pure affine bookkeeping: the first equation gives `h3 - (1 - s1) * h1 = s1 * h2` and the
-- second is `t * h3 = s1 * h2`; subtracting them gives `(1 - t) * h3 = (1 - s1) * h1`.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R2.H3 := by
  intro h1 h2 h3 s1 t e1 e2
  linear_combination e1 - e2