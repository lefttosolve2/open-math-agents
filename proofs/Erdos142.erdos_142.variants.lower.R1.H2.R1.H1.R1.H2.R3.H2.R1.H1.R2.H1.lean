import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2

-- Shorter proof: ported from the twin step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R3.H3.R1.H1 (identical hypothesis statement).
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2.H1 := by
  intro n x hx
  exact (Nat.le_floor_iff hx).symm
