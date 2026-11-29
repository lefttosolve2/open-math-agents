import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, ho⟩
    obtain ⟨k, hk⟩ := ho
    have hcast : (p : ZMod 3) = 2 := by
      rw [ZMod.natCast_eq_natCast_iff', hp, Nat.mod_eq_of_lt (by decide : 2 < 3)]
    have hzero : ((1 + p ^ e : ℕ) : ZMod 3) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hcast, hk]
      have hsq : (2 : ZMod 3) ^ 2 = 1 := by decide
      calc
        (1 : ZMod 3) + (2 : ZMod 3) ^ (2 * k + 1)
            = 1 + (2 : ZMod 3) ^ (2 * k) * 2 := by rw [pow_succ]
        _ = 1 + ((2 : ZMod 3) ^ 2) ^ k * 2 := by rw [pow_mul]
        _ = 1 + (1 : ZMod 3) ^ k * 2 := by rw [hsq]
        _ = 0 := by simp
    exact (ZMod.natCast_eq_zero_iff (1 + p ^ e) 3).mp hzero
  · intro h
    have hne : ((1 + p ^ e : ℕ) : ZMod 3) ≠ 0 := by
      rcases h with hp | ⟨hp, he⟩
      · have hcast : (p : ZMod 3) = 1 := by
          rw [ZMod.natCast_eq_natCast_iff', hp, Nat.mod_eq_of_lt (by decide : 1 < 3)]
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hcast]
        simp
        decide
      · obtain ⟨k, hk⟩ := he
        have hcast : (p : ZMod 3) = 2 := by
          rw [ZMod.natCast_eq_natCast_iff', hp, Nat.mod_eq_of_lt (by decide : 2 < 3)]
        have hsq : (2 : ZMod 3) ^ 2 = 1 := by decide
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hcast, hk, two_mul, pow_mul, hsq, one_pow]
        decide
    intro hdvd
    exact hne ((ZMod.natCast_eq_zero_iff (1 + p ^ e) 3).mpr hdvd)
