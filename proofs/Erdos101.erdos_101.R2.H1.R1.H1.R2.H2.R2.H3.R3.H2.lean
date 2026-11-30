import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R3
-- Credit: @synrize
-- H2 := ∀ h1 h2 h3 s1 t : ℝ,     h3 = (1 - s1) * h1 + s1 * h2 →     t * h3 = s1 * h2 →     (1 - t) * h3 = (1 - s1) * h1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3.H2 := by
  intro h1 h2 h3 s1 t e1 e2
  linear_combination e1 - e2
