import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R3

-- Credit: @webtrading111

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R3.H3 := by
  intro p m _ hdvd
  exact padicValNat.eq_zero_of_not_dvd hdvd
