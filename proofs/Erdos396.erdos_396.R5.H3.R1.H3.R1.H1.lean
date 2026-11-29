import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R5.H3.R1.H3.R1.H1

Elementary integer-square-root bound `T / B + Nat.sqrt (M * T) + 1 ≤ 2 * (T / B)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1.H1 := by
  intro B M T hB hM hT
  set s := Nat.sqrt (M * T)
  have hs_sq : s * s ≤ M * T := Nat.sqrt_le (M * T)
  have hMT : 36 ≤ M * T := by nlinarith
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have h3Bs_sq : (3 * B * s) * (3 * B * s) ≤ T * T := by nlinarith
  have h3Bs : 3 * B * s ≤ T := by nlinarith
  have hBs1 : (s + 1) * B ≤ T := by nlinarith
  have hdiv : s + 1 ≤ T / B := (Nat.le_div_iff_mul_le (by omega)).mpr hBs1
  omega
