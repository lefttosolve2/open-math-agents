import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R1.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1.H1 := by
  intro k t p hp hle
  have hdiv : p ∣ (k + 1).factorial := Nat.dvd_factorial (Nat.Prime.pos hp) hle
  have hpow : p ^ (k + 1) ∣ (k + 1).factorial ^ (k + 1) :=
    Nat.pow_dvd_pow_of_dvd hdiv (k + 1)
  exact dvd_mul_of_dvd_right hpow t

