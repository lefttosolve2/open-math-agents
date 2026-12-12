import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4.H1.R1.H1.R1.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4.H1.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Finset


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1.H3 := by
  intro a b p _ hp hq
  have ha : p ∣ a := hq.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))
  have hg := Nat.dvd_gcd ha hp
  rw [pow_two]
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)) ▸
    (show p * p ∣ Nat.gcd a b * (a / Nat.gcd a b) from Nat.mul_dvd_mul hg hq)
