import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R2.H1.R2.H1

Credit: @DPS0340
-/

namespace Proof1052R2H2R3H2R2H2R2H1R2H1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R2.H1 := by
  intro p e hp hp2 h
  have hp_odd : p % 2 = 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
  have hmod4 : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h1
    · have h2 : (p * p) % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h1 | h1 <;> (rw [Nat.mul_mod, h1]; try norm_num)
      rw [← two_mul, pow_mul, pow_two, Nat.pow_mod, h2, one_pow]; try norm_num
    · rw [Nat.pow_mod, h1, one_pow]; try norm_num
  have hlo : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp (by omega)
  have hhi : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun hle => by
    have : 2 ^ 2 ∣ 1 + p ^ e := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle
    omega
  omega

end Proof1052R2H2R3H2R2H2R2H1R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R2.H1 :=
  Proof1052R2H2R3H2R2H2R2H1R2H1.h1
