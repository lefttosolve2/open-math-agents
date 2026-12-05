import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R3.H1
/-! p ≤ k+1 gives p ∣ (k+1)!, so p^(k+1) ∣ ((k+1)!)^(k+1). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3.H1 := by
  intro k t p hp _ hle
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hle) _) _
