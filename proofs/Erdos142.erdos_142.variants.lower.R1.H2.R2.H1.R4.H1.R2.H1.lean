import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R4.H1.R2.H1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R2.H1 := by
  intro x t hx
  constructor
  · intro h
    have hfirst := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at hfirst
    have hsecond := Real.log_le_log (Real.exp_pos _) hfirst
    simpa only [Real.log_exp] using hsecond
  · intro h
    have hfirst := Real.exp_le_exp.mpr h
    rw [Real.exp_log (Real.log_pos hx)] at hfirst
    have hsecond := Real.exp_le_exp.mpr hfirst
    rwa [Real.exp_log (lt_trans zero_lt_one hx)] at hsecond
