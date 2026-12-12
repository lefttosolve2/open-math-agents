import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2_H2_R1.H3 := by
  intro r q d h1 h2
  obtain ⟨k, hk⟩ := h2
  rw [← ZMod.natCast_eq_natCast_iff]
  have h3 := (ZMod.natCast_eq_zero_iff (1 + r ^ d) (q ^ 2)).mpr h1
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at h3
  rw [Nat.cast_pow, Nat.cast_one]
  have h4 : (r : ZMod (q ^ 2)) ^ d = -1 := by linear_combination h3
  rw [hk, show 2 * d * k = d * (2 * k) by ring, pow_mul, h4, pow_mul]
  simp
