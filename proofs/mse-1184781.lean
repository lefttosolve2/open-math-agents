import OMAStatements.S_mse_1184781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1184781.main := by
  intro a b p hp
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have ha := Real.rpow_nonneg (abs_nonneg a) p
  have hb := Real.rpow_nonneg (abs_nonneg b) p
  have h2 : (0 : ℝ) ≤ 2 ^ p := Real.rpow_nonneg (by norm_num) p
  have tri : |a + b| ≤ |a| + |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, neg_abs_le b], by linarith [le_abs_self a, le_abs_self b]⟩
  rcases le_total |a| |b| with h | h
  · calc |a + b| ^ p ≤ (2 * |b|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp0
      _ = 2 ^ p * |b| ^ p := Real.mul_rpow (by norm_num) (abs_nonneg _)
      _ ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := mul_le_mul_of_nonneg_left (by linarith) h2
  · calc |a + b| ^ p ≤ (2 * |a|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp0
      _ = 2 ^ p * |a| ^ p := Real.mul_rpow (by norm_num) (abs_nonneg _)
      _ ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := mul_le_mul_of_nonneg_left (by linarith) h2
