import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R3.H1 := by
  intro p e
  refine ⟨fun ⟨h3, k, hk⟩ => ?_, fun h => ?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h3, hk, pow_succ, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    rcases h with h3 | ⟨h3, k, hk⟩
    · rw [h3, one_pow]; norm_num
    · rw [h3, hk, ← two_mul, pow_mul]
      norm_num [Nat.pow_mod]
