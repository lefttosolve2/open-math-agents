import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R2
import Mathlib
-- adapted from proofs/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.R2.H1.lean by @weed1231

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.R2.H1: exact natural floor bound.
-- Credit: @weed1231
-- Reuses the original rounding proof of weed1231 from PR 99840 with credit.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R2.H1 := by
  intro n x hx
  constructor
  · exact Nat.le_floor
  · intro h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hx)
