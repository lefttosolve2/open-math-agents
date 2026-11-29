import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R2.H2.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ k t p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ t * Nat.factorial (k + 1) ^ (k + 1)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H1
  intro k t p hp hle
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hle) _) t
