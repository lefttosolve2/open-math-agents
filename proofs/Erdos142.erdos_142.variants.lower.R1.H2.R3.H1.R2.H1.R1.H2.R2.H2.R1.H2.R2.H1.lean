import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R1.H2.R2
-- Credit: @Greenwoodyy
-- For nonnegative x this is Mathlib's natural-floor criterion `Nat.le_floor_iff`, read right to left.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R2.H1 := by
  intro n x hx
  exact (Nat.le_floor_iff hx).symm
