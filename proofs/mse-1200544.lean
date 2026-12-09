import OMAStatements.S_mse_1200544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1200544.main := by
  have hb : Filter.Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 3)) Filter.atTop Filter.atTop := tendsto_rpow_atTop (by norm_num)
  have hup := tendsto_inv_atTop_zero.comp hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    exact sub_nonneg.mpr (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    show (x + 1) ^ ((1 : ℝ) / 3) - x ^ ((1 : ℝ) / 3) ≤ (x ^ ((1 : ℝ) / 3))⁻¹
    have ha3 : ((x + 1) ^ ((1 : ℝ) / 3)) ^ 3 = x + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hb3 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hb1 : 1 ≤ x ^ ((1 : ℝ) / 3) := Real.one_le_rpow hx (by norm_num)
    have hab : x ^ ((1 : ℝ) / 3) ≤ (x + 1) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    set a := (x + 1) ^ ((1 : ℝ) / 3) with ha
    set b := x ^ ((1 : ℝ) / 3) with hbdef
    have hd : (a - b) * (a ^ 2 + a * b + b ^ 2) = 1 := by linear_combination ha3 - hb3
    have hab0 : 0 ≤ a - b := by linarith
    have hbig : b ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith
    have h1 : (a - b) * b ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hbig hab0]
    have hb0 : b ≠ 0 := (by linarith : (0 : ℝ) < b).ne'
    calc a - b = (a - b) * b * b⁻¹ := by
          first
          | (field_simp; done)
          | (field_simp; ring)
      _ ≤ 1 * b⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (by linarith))
      _ = b⁻¹ := one_mul _
