import OMAStatements.S_mse_1023433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1023433.main := by
  intro p hp x y
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hxp : 0 ≤ |x| ^ p := Real.rpow_nonneg hx p
  have hyp : 0 ≤ |y| ^ p := Real.rpow_nonneg hy p
  have h2p : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  have tri : |x + y| ≤ |x| + |y| := by first | exact abs_add_le x y | exact abs_add x y
  rcases le_total |x| |y| with h | h
  · calc |x + y| ^ p ≤ (2 * |y|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp.le
      _ = 2 ^ p * |y| ^ p := Real.mul_rpow (by norm_num) hy
      _ ≤ 2 ^ p * (|x| ^ p + |y| ^ p) := by nlinarith [mul_nonneg h2p hxp]
  · calc |x + y| ^ p ≤ (2 * |x|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp.le
      _ = 2 ^ p * |x| ^ p := Real.mul_rpow (by norm_num) hx
      _ ≤ 2 ^ p * (|x| ^ p + |y| ^ p) := by nlinarith [mul_nonneg h2p hyp]
