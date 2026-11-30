import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R3_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R3.H4.R3.H2.R1.H1
-- Credit: @aribradshaw

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R3_H2_R1.H1 := by
  intro k t p hp hle
  have hfac : p ∣ Nat.factorial (k + 1) := Nat.dvd_factorial hp.pos hle
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hfac (k + 1)) t
