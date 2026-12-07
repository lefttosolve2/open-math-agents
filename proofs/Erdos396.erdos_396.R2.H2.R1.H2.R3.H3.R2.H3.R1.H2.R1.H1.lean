import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R1_H2_R1

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H3.R1.H2.R1.H1 (identical hypothesis statement).
-- Take r = 0.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R1_H2_R1.H1 := by
  rintro n p _ rfl h
  exact ⟨0, by simpa using h⟩
