import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R3.H4.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R3.H4.R1
-- Credit: @theopavlove
-- The statement is the one of step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H1, already
-- proved by @dogaozden (proofs/Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H1.lean, merged):
-- every prime p <= k + 1 divides (k + 1)!, so its (k + 1)-st power divides the (k + 1)-st power of the
-- factorial, hence divides any multiple of it. The proof below is that argument.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1.H1 := by
  intro k t p hp hpk
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) (k + 1)) t
