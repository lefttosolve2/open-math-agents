import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R1

-- A prime at most k + 1 divides (k + 1)!, so its (k + 1)-st power divides that factorial power times t.
-- Credit: @25wrt2wrbr-max

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R1.H1 := by
  intro k t p hp hpk
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) (k + 1)) t
