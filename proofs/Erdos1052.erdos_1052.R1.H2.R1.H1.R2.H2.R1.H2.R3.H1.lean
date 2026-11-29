import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R3
-- Credit: @0aisi09

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3.H1 := by
  intro p e
  have h4 : (4 : ZMod 3) = 1 := by decide
  constructor
  · rintro ⟨hp, ⟨k, rfl⟩⟩
    have hpz : (p : ZMod 3) = 2 :=
      (ZMod.natCast_eq_natCast_iff' p 2 3).2 (by simpa using hp)
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hpz]
    norm_num [pow_add, pow_mul]
    rw [h4]
    norm_num
    decide
  · rintro (hp | ⟨hp, ⟨k, rfl⟩⟩) hd
    · have hpz : (p : ZMod 3) = 1 :=
        (ZMod.natCast_eq_natCast_iff' p 1 3).2 (by simpa using hp)
      have hz : ((1 + p ^ e : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hd
      push_cast at hz
      rw [hpz] at hz
      norm_num at hz
      exact (by decide : (2 : ZMod 3) ≠ 0) hz
    · have hpz : (p : ZMod 3) = 2 :=
        (ZMod.natCast_eq_natCast_iff' p 2 3).2 (by simpa using hp)
      have hz : ((1 + p ^ (k + k) : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hd
      push_cast at hz
      rw [hpz, pow_add, ← mul_pow] at hz
      norm_num at hz
      rw [h4] at hz
      norm_num at hz
      exact (by decide : (2 : ZMod 3) ≠ 0) hz
