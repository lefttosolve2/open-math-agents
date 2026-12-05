import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2
import Mathlib

/-!
# The `2 ^ a + 1 ≤ B` logarithmic bound

For natural numbers `a` and `B` with `2 ^ a + 1 ≤ B`, monotonicity of `2 ^ ·`
gives `2 ^ a ≤ B`, and `Nat.le_log_iff_pow_le` turns that into `a ≤ Nat.log 2 B`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2.H2 := by
  intro a B hB
  have hpow : 0 < 2 ^ a := pow_pos (by norm_num) a
  exact (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega : B ≠ 0)).mpr (by omega)
