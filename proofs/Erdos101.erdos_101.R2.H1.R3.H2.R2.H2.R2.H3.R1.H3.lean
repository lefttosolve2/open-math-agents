import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R2.H3.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R2.H3.R1
-- Credit: @josusanmartin
-- Points with a fixed difference of coordinates lie on a line of slope one.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2_H3_R1.H3 := by
  intro c S h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[c, 0], !₂[1, 1], fun p hp => ⟨p 1, ?_⟩⟩
  have hc := h p hp
  ext i
  fin_cases i <;> simp <;> linarith
