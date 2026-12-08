import OMAStatements.S_mse_394648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_394648.main := by
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1001 by norm_num)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 999 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 1000 by norm_num)
  have ha := Real.sqrt_nonneg 1001
  have hb := Real.sqrt_nonneg 999
  have hc : 0 < Real.sqrt 1000 := Real.sqrt_pos.mpr (by norm_num)
  have hab : Real.sqrt 1001 ≠ Real.sqrt 999 := by
    intro h
    have h4 : Real.sqrt 1001 ^ 2 = Real.sqrt 999 ^ 2 := by rw [h]
    rw [h1, h2] at h4
    norm_num at h4
  have hd : 0 < (Real.sqrt 1001 - Real.sqrt 999) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hab)))
  have hlt : (Real.sqrt 1001 + Real.sqrt 999) ^ 2 < (2 * Real.sqrt 1000) ^ 2 := by nlinarith
  nlinarith [hlt, ha, hb, hc]
