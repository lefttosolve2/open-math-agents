import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H2.R2.H2

Credit: @DPS0340
-/

namespace ProofR2H2R2H2R1H2R2H2R2H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R2.H2 := by
  rintro p e _ _ hp4 ⟨k, rfl⟩
  have hpow4 : p ^ (2 * k + 1) % 4 = 3 := by
    have hsq : (p * p) % 4 = 1 := by rw [Nat.mul_mod, hp4]; try norm_num
    rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp4]
    try norm_num
  have h4dvd : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd

end ProofR2H2R2H2R1H2R2H2R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R2.H2 :=
  ProofR2H2R2H2R1H2R2H2R2H2.h2
