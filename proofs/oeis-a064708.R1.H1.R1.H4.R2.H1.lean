import OMAReductions.R_oeis_a064708_R1_H1_R1_H4_R2

theorem OMA.solution :
    OMA.R_oeis_a064708_R1_H1_R1_H4_R2.H1 := by
  intro hrun
  have hzero := hrun 0 (by omega)
  norm_num at hzero
