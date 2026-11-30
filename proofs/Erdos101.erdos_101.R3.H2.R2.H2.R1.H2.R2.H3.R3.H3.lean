import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3.R3.H3
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3.H3 := by
  intro a b hab c hc h
  apply hab
  have h1 : c • (b - a) = 0 := add_left_cancel_iff.mp (h.trans (add_zero a).symm)
  rcases smul_eq_zero.mp h1 with hc0 | hv
  · exact absurd hc0 hc
  · exact (sub_eq_zero.mp hv).symm
