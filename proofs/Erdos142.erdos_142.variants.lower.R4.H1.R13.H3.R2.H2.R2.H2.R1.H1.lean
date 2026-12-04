import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R2.H2.R2.H2.R1.H1
-- H1 := forall (n : Nat) (x : Real), 0 <= x -> ((n : Real) <= x <-> n <= floor x)
-- Credit: @ZLY-nanjing
-- Mathlib's Nat.le_floor_iff is exactly this natural-floor criterion.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2_H2_R1.H1
  intro n x hx
  exact (Nat.le_floor_iff hx).symm
