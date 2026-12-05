import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1

/-!
Dyadic monotonicity of the finite-group counting function.

Source: merged reduction Erdos1160.erdos_1160.R1,
using g_le_g_two_mul.
License: Apache-2.0.
-/

open Erdos1160

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1.H2 := by
  intro m hm
  have he : m - 1 + 1 = m := by omega
  have hp : (2 : ℕ) * 2 ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', he]
  have h :=
    OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul
      (2 ^ (m - 1))
  rw [hp] at h
  exact h
