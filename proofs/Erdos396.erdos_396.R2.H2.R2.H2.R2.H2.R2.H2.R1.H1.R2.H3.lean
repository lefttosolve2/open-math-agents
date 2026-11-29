import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H3 := by
  intro k D M B T hD hB hT1 hT2
  have hBpos : 0 < B := by nlinarith
  have h1 : 4 * (D * (2 * (k + 1) * (T / B))) ≤ T := by
    have hmul := Nat.mul_div_le T B
    have hle : 8 * D * (k + 1) * (T / B) ≤ B * (T / B) := Nat.mul_le_mul_right (T / B) hB
    linarith
  have h2 : 4 * (D * (2 * (k + 1) * Nat.sqrt (M * T))) ≤ T := by
    have hsq : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le (M * T)
    have hlhs_sq : (8 * D * (k + 1) * Nat.sqrt (M * T)) ^ 2 ≤ T ^ 2 := by
      have h1' : (8 * D * (k + 1) * Nat.sqrt (M * T)) ^ 2 =
          64 * D ^ 2 * (k + 1) ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
      rw [h1']
      calc 64 * D ^ 2 * (k + 1) ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T))
          ≤ 64 * D ^ 2 * (k + 1) ^ 2 * (M * T) := Nat.mul_le_mul_left _ hsq
        _ = (64 * D ^ 2 * (k + 1) ^ 2 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right T hT1
        _ = T ^ 2 := by ring
    have hle : 8 * D * (k + 1) * Nat.sqrt (M * T) ≤ T := by nlinarith
    linarith
  have h3 : 4 * (D * (2 * (k + 1) * 1)) < T := by linarith
  have hexp : D * (2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) =
      D * (2 * (k + 1) * (T / B)) + D * (2 * (k + 1) * Nat.sqrt (M * T)) +
        D * (2 * (k + 1) * 1) := by ring
  omega
