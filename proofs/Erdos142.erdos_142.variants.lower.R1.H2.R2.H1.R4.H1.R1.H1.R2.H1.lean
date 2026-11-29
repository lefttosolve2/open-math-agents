import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R4.H1.R1.H1.R2.H1: weighted-centering equivalence for finite averages.
-- Credit: @weed1231
-- Reuses the original averaging argument by weed1231 from PR 70379 on this distinct parent.
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H1_R2.H1 := by
  intro M F G b t
  simp_rw [sub_mul]
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect]
  constructor <;> intro h <;> linarith
