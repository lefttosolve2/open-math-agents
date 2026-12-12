import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R3_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R3_H2_R1.H3 := by
  intro k L hL
  refine ⟨4 * L * (k + 1) + 2 * k + 2, by omega, fun M => ?_⟩
  obtain ⟨r0, hr0⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℚ) < 1 / (48 * (L : ℚ) * ((k : ℚ) + 1)) by positivity) (show (2 / 3 : ℚ) < 1 by norm_num)
  refine ⟨r0 + 1, by omega, 4 * (4 * L * (k + 1)) * (4 * L * (k + 1)) * (M + 1) + 1, fun T hT => ?_⟩
  have hA1 : 1 ≤ 4 * L * (k + 1) := Nat.mul_pos (by omega) (by omega)
  have h1 : (T / (4 * L * (k + 1) + 2 * k + 2)) * (4 * L * (k + 1)) ≤ T :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.div_mul_le_self T _)
  have h2 : (4 * L * (k + 1)) * (Nat.sqrt (M * T) + 1) ≤ T := by
    by_contra hc
    push_neg at hc
    have hs : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le (M * T)
    generalize Nat.sqrt (M * T) = s at hc hs
    generalize 4 * L * (k + 1) = A at hc hT hA1
    have hAA : A ≤ A * A := Nat.le_mul_of_pos_left A (by omega)
    have hT2 : 2 * A ≤ T := by nlinarith
    have h3 : T ≤ 2 * A * s := by nlinarith
    have h4 : T * T ≤ (2 * A * s) * (2 * A * s) := Nat.mul_le_mul h3 h3
    have h5 : (2 * A * s) * (2 * A * s) = 4 * A * A * (s * s) := by ring
    have h6 : 4 * A * A * (s * s) ≤ 4 * A * A * (M * T) := Nat.mul_le_mul_left _ hs
    have h7 : T * T ≤ (4 * A * A * M) * T := by nlinarith
    have h8 : T ≤ 4 * A * A * M := Nat.le_of_mul_le_mul_right h7 (by omega)
    nlinarith
  have hnat : 4 * L * ((k + 1) * (T / (4 * L * (k + 1) + 2 * k + 2) + Nat.sqrt (M * T) + 1)) ≤ 2 * T := by
    have e : 4 * L * ((k + 1) * (T / (4 * L * (k + 1) + 2 * k + 2) + Nat.sqrt (M * T) + 1)) =
        (T / (4 * L * (k + 1) + 2 * k + 2)) * (4 * L * (k + 1)) +
          (4 * L * (k + 1)) * (Nat.sqrt (M * T) + 1) := by ring
    omega
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hTq : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  have hq1 : (((k + 1) * (T / (4 * L * (k + 1) + 2 * k + 2) + Nat.sqrt (M * T) + 1) : ℕ) : ℚ) ≤
      (T : ℚ) / (2 * L) := by
    rw [le_div_iff₀ (by positivity)]
    have : ((4 * L * ((k + 1) * (T / (4 * L * (k + 1) + 2 * k + 2) + Nat.sqrt (M * T) + 1)) : ℕ) : ℚ)
        ≤ ((2 * T : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at this ⊢
    linarith
  have hq2 : 12 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ (r0 + 1) ≤ (T : ℚ) / (4 * L) := by
    have hp : (2 / 3 : ℚ) ^ (r0 + 1) ≤ (2 / 3) ^ r0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hc : (2 / 3 : ℚ) ^ r0 * (48 * (L : ℚ) * ((k : ℚ) + 1)) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hr0
    have hpos : (0 : ℚ) < 48 * (L : ℚ) * ((k : ℚ) + 1) := by positivity
    have hq : (2 / 3 : ℚ) ^ (r0 + 1) * (48 * (L : ℚ) * ((k : ℚ) + 1)) ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    calc 12 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ (r0 + 1) * (4 * L)
        = (T : ℚ) * ((2 / 3 : ℚ) ^ (r0 + 1) * (48 * (L : ℚ) * ((k : ℚ) + 1))) := by ring
      _ ≤ (T : ℚ) * 1 := mul_le_mul_of_nonneg_left hq hTq.le
      _ = T := mul_one _
  have h3 : (T : ℚ) / (2 * L) + (T : ℚ) / (4 * L) < (T : ℚ) / L := by
    have e : (T : ℚ) / (2 * L) + (T : ℚ) / (4 * L) = (3 / 4) * ((T : ℚ) / L) := by
      field_simp; ring
    rw [e]
    have : (0 : ℚ) < (T : ℚ) / L := by positivity
    linarith
  linarith
