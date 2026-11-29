import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2
import Mathlib.Data.ZMod.Basic

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H2
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2.H2 := by
  intro p e hp he
  rcases he with ⟨k, rfl⟩
  have hpz : (p : ZMod 3) = 2 := by
    have : (p : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
      rw [ZMod.natCast_eq_natCast_iff]
      change p % 3 = 2 % 3
      rw [hp, Nat.mod_eq_of_lt (by decide : (2 : ℕ) < 3)]
    simpa using this
  have hpow : (p : ZMod 3) ^ (2 * k + 1) = 2 := by
    rw [hpz]
    have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
    calc
      (2 : ZMod 3) ^ (2 * k + 1) = (2 : ZMod 3) ^ (2 * k) * 2 := by rw [pow_add, pow_one]
      _ = ((2 : ZMod 3) ^ 2) ^ k * 2 := by rw [pow_mul]
      _ = (1 : ZMod 3) ^ k * 2 := by rw [h2]
      _ = 2 := by simp
  have hz : ((1 + p ^ (2 * k + 1) : ℕ) : ZMod 3) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hpow]
    decide
  exact (ZMod.natCast_eq_zero_iff 3 (1 + p ^ (2 * k + 1))).mp hz
