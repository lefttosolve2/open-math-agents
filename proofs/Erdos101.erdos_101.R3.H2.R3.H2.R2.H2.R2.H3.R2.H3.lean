import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2_H3_R2

-- Shorter proof: ported from the twin step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R2.H3.R2.H3 (identical hypothesis statement).
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2_H3_R2.H3 := by
  intro h1 h2 h3 s1 t h e
  nlinarith [h, e]
