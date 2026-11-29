import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R2.H1.R3.H1

Credit: @DPS0340
-/

namespace Proof1052R2H2R3H2R2H2R2H1R3H1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hp3, ⟨k, rfl⟩⟩
    have hsq : (p * p) % 3 = 1 := by rw [Nat.mul_mod, hp3]; try norm_num
    have hpow : p ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp3]
      try norm_num
    omega
  · rintro (hp3 | ⟨hp3, ⟨k, rfl⟩⟩)
    · have hpow : p ^ e % 3 = 1 := by rw [Nat.pow_mod, hp3, one_pow]; try norm_num
      omega
    · have hsq : (p * p) % 3 = 1 := by rw [Nat.mul_mod, hp3]; try norm_num
      have hpow : p ^ (k + k) % 3 = 1 := by
        rw [← two_mul, pow_mul, pow_two, Nat.pow_mod, hsq, one_pow]; try norm_num
      omega

end Proof1052R2H2R3H2R2H2R2H1R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R3.H1 :=
  Proof1052R2H2R3H2R2H2R2H1R3H1.h1
