import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H2.R1.H2.R2.H1:
-- the natural-floor criterion for a nonnegative real bound (Mathlib's Nat.le_floor_iff).

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R2.H1 :=
  fun _ _ hx => (Nat.le_floor_iff hx).symm
