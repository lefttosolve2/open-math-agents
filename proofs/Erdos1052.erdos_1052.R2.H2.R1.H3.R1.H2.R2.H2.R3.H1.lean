import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H2_R3
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H2.R3.H1`: divisibility of `1 + p ^ e` by 3 according to `p % 3` and the parity of `e`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H2_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hp3, ⟨k, rfl⟩⟩
    have hsq : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp3]
    have hpow : p ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_succ, Nat.mul_mod, pow_mul, Nat.pow_mod, hsq, one_pow, hp3]; decide
    omega
  · rintro (hp3 | ⟨hp3, ⟨k, rfl⟩⟩)
    · have hpow : p ^ e % 3 = 1 := by rw [Nat.pow_mod, hp3, one_pow]; decide
      omega
    · have hsq : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp3]
      have hpow : p ^ (k + k) % 3 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]; decide
      omega
