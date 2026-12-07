import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R2.H2.R3.H2.R1.H1 (identical hypothesis statement).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2.H3 := by
  intro T m E hE h
  have hc := Finset.card_sdiff_add_card_eq_card hE
  rw [Finset.card_range] at hc
  omega
