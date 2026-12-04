import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1.H1.R1.H2.R2.H1
-- H1 := forall (n : Nat) (x : Real), x <= (n : Real) <-> ceil x <= n
-- Credit: @ZLY-nanjing
-- Mathlib's Nat.ceil_le is exactly the natural-ceiling criterion; use its symmetry.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1_H2_R2.H1
  intro n x
  exact Nat.ceil_le.symm
