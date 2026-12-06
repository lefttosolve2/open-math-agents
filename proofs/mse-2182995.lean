import OMAStatements.S_mse_2182995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2182995.main := by
  have hinv : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  constructor
  · have hn : Filter.Tendsto (fun x : ℝ => 2 + x⁻¹ + x⁻¹ ^ 2) Filter.atTop (nhds (2 + 0 + 0 ^ 2)) :=
      (tendsto_const_nhds.add hinv).add (hinv.pow 2)
    have hd : Filter.Tendsto (fun x : ℝ => 1 - 3 * x⁻¹ + x⁻¹ ^ 2) Filter.atTop (nhds (1 - 3 * 0 + 0 ^ 2)) :=
      (tendsto_const_nhds.sub (hinv.const_mul 3)).add (hinv.pow 2)
    have h := hn.div hd (by norm_num)
    have h2 : ((2 : ℝ) + 0 + 0 ^ 2) / (1 - 3 * 0 + 0 ^ 2) = 2 := by norm_num
    rw [h2] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    have e1 : x ^ 2 * (2 + x⁻¹ + x⁻¹ ^ 2) = 2 * x ^ 2 + x + 1 := by
      linear_combination (x + x * x⁻¹ + 1) * hx1
    have e2 : x ^ 2 * (1 - 3 * x⁻¹ + x⁻¹ ^ 2) = x ^ 2 - 3 * x + 1 := by
      linear_combination (x * x⁻¹ + 1 - 3 * x) * hx1
    rw [← e1, ← e2, mul_div_mul_left _ _ (pow_ne_zero 2 hx.ne')]
    rfl
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      refine div_nonneg ?_ hx.le
      linarith [Int.floor_le x]
    · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      rw [div_le_iff₀ hx, inv_mul_cancel₀ hx.ne']
      linarith [Int.lt_floor_add_one x]
