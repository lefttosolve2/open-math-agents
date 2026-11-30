import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2_H3_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, k, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, pow_add, pow_mul,
      show 2 ^ 2 = 4 by rfl, pow_one, Nat.mul_mod, Nat.pow_mod]
    norm_num
  · rintro (hp | ⟨hp, k, rfl⟩)
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp]
      norm_num
    · rw [← two_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, pow_mul,
        show 2 ^ 2 = 4 by rfl, Nat.pow_mod]
      norm_num
