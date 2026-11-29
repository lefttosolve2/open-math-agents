import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R3.H4.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R3.H4.R1
-- Credit: @zanperko
-- A prime at most k + 1 divides (k + 1)!, so its (k + 1)-st power divides the (k + 1)-st power.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1.H1 := by
  intro k t p hp hle
  have h : p ∣ Nat.factorial (k + 1) := hp.dvd_factorial.mpr hle
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd h (k + 1)) t
