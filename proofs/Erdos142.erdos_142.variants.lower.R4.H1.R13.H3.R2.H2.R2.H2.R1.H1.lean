import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R2.H2.R2.H2.R1.H1: exact natural floor bound.
-- Credit: @weed1231
-- Reuses the original rounding proof of weed1231 from PR 99840 with credit.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2_H2_R1.H1 := by
  intro n x hx
  constructor
  · exact Nat.le_floor
  · intro h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hx)
