import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R2.H2.R1

/-! Since p is at most k+1, p divides (k+1)! (Nat.dvd_factorial). Raising to the power k+1 keeps the divisibility, and so does multiplying by t. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro k t p hp hpk
  have h1 : p ∣ Nat.factorial (k + 1) := Nat.dvd_factorial hp.pos hpk
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd h1 (k + 1)) t
