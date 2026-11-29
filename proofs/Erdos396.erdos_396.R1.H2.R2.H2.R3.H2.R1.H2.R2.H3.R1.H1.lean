import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1.H1 := by

  intro k t p hp hle
  have hdiv : p ∣ (k + 1).factorial := Nat.dvd_factorial (Nat.Prime.pos hp) hle
  have hpow : p ^ (k + 1) ∣ (k + 1).factorial ^ (k + 1) :=
    pow_dvd_pow_of_dvd hdiv (k + 1)
  exact dvd_mul_of_dvd_right hpow t
