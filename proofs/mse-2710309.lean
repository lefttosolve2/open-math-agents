import OMAStatements.S_mse_2710309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2710309.main := by
  apply squeeze_zero_norm' (a := fun x : ℝ => 1 / Real.sqrt x)
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hsq := Real.sq_sqrt hx.le
    have hc := Real.abs_cos_le_one (x - x ^ 2)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hs, abs_of_pos (by linarith : (0 : ℝ) < x + 1),
      div_le_div_iff₀ (by linarith) hs]
    have e : Real.sqrt x * |Real.cos (x - x ^ 2)| * Real.sqrt x = x * |Real.cos (x - x ^ 2)| := by
      linear_combination |Real.cos (x - x ^ 2)| * hsq
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hc hx.le]
  · exact (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr (fun x => by simp [one_div])
