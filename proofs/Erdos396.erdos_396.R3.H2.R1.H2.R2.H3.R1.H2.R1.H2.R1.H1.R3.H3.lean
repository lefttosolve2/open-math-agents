import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro B k u hk hB
  have hf : k + 1 ≤ B.factorial := (Nat.self_le_factorial B).trans' hB
  have hge2 : 2 ≤ B.factorial := by omega
  have hsq : B.factorial ^ 2 ≤ B.factorial ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2b : 2 * B.factorial ≤ B.factorial ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hge2
  have hmul : B.factorial ^ (k + 1) ≤ B.factorial ^ (k + 1) * (u + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega
