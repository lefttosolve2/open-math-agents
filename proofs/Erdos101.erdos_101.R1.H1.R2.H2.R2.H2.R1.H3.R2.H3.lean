import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R2

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R1.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R1.H3.R2
-- Credit: @synrize
-- H3 := ∀ h1 h2 h3 s1 t : ℝ, h3 = (1 - s1) * h1 + s1 * h2 → t * h3 = s1 * h2 → (1 - t) * h3 = (1 - s1) * h1
--
-- Pure affine bookkeeping: from `h3 = (1 - s1) h1 + s1 h2` we get
-- `h3 - (1 - s1) h1 = s1 h2`, and subtracting `t h3 = s1 h2` gives the claim.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R2.H3 := by
  intro h1 h2 h3 s1 t e1 e2
  linear_combination e1 - e2
