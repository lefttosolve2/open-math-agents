import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1
import Mathlib

/-! Every prime `p ≤ k + 1` satisfies `p ^ (k + 1) ∣ t * (k + 1)! ^ (k + 1)`. -/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3_H4_R1.H1 := by
  intro k t p hp hle
  have hdiv : p ∣ Nat.factorial (k + 1) := Nat.dvd_factorial hp.pos hle
  have hpow : p ^ (k + 1) ∣ Nat.factorial (k + 1) ^ (k + 1) :=
    pow_dvd_pow_of_dvd hdiv (k + 1)
  exact dvd_mul_of_dvd_right hpow t
