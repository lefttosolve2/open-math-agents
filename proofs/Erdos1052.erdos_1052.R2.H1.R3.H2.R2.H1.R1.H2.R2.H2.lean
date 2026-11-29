import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2.H2 := by
  intro p e hp hp2 hp4 ho
  obtain ⟨k, hk⟩ := ho
  have hcast : (p : ZMod 4) = 3 := by
    rw [ZMod.natCast_eq_natCast_iff', hp4, Nat.mod_eq_of_lt (by decide : 3 < 4)]
  have hzero : ((1 + p ^ e : ℕ) : ZMod 4) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hcast, hk]
    have hsq : (3 : ZMod 4) ^ 2 = 1 := by decide
    calc
      (1 : ZMod 4) + (3 : ZMod 4) ^ (2 * k + 1)
          = 1 + (3 : ZMod 4) ^ (2 * k) * 3 := by rw [pow_succ]
      _ = 1 + ((3 : ZMod 4) ^ 2) ^ k * 3 := by rw [pow_mul]
      _ = 1 + (1 : ZMod 4) ^ k * 3 := by rw [hsq]
      _ = 0 := by simp
  have hdvd : 2 ^ 2 ∣ 1 + p ^ e := by
    simpa using (ZMod.natCast_eq_zero_iff (1 + p ^ e) 4).mp hzero
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd
