import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro c p d hc hd hle hlt
  have hsub : (p + d) - p = d := Nat.add_sub_cancel_left p d
  rw [hsub]
  have h2c : (2 * c - 1) * d + d = 2 * c * d := by
    have : 2 * c - 1 + 1 = 2 * c := by omega
    calc
      (2 * c - 1) * d + d = (2 * c - 1 + 1) * d := by ring
      _ = 2 * c * d := by rw [this]
  have hcd_le : c * d ≤ (2 * c - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, lt_of_le_of_lt hcd_le hlt, ?_, ?_⟩
  · linarith
  · linarith
