import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H1
-- Credit: @BobAlex1234
-- A prime that does not divide m has p-adic valuation 0.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3.H1 := by
  intro p m _ h
  exact padicValNat.eq_zero_of_not_dvd h
