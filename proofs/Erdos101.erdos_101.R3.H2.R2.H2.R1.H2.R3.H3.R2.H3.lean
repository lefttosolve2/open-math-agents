import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3.R2.H3: finite Cauchy-Schwarz inequality.
-- Credit: @synrize
-- This is exactly Mathlib's sq_sum_le_card_mul_sum_sq (Chebyshev/Cauchy-Schwarz for Finsets).

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2.H3 := by
  intro I f
  exact sq_sum_le_card_mul_sum_sq
