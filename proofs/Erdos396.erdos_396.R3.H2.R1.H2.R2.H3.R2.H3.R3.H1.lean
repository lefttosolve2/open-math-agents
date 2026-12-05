import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3
import Mathlib

/-- If `p` is a prime with `p ≤ k + 1`, then `p` divides `(k + 1)!`, so
`p ^ (k + 1)` divides `(k + 1)! ^ (k + 1)` and therefore any multiple of it. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3.H1 := by
  intro k t p hp ht hpk
  have hdvd : p ∣ (k + 1).factorial := hp.dvd_factorial.mpr hpk
  have hpow : p ^ (k + 1) ∣ (k + 1).factorial ^ (k + 1) :=
    pow_dvd_pow_of_dvd hdvd (k + 1)
  exact dvd_mul_of_dvd_right hpow t
