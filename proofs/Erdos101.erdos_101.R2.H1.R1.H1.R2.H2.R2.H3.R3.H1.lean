import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R3
-- Credit: @josusanmartin
-- Each line of a triple of T' is a four rich line of S, so it meets S in exactly four points.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3.H1 := by
  intro S _ T' hT e he
  have h4 := (hT e he).2
  rw [← Set.ncard_coe_finset]
  convert h4 using 2
  ext x
  simp [and_comm]
