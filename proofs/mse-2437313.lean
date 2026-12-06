import OMAStatements.S_mse_2437313
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2437313.main := by
  intro f hf
  have h0 : f 0 = 0 := by
    have := hf 0
    rw [sq, mul_zero] at this
    exact abs_nonpos_iff.mp this
  rw [hasDerivAt_iff_tendsto_slope]
  apply squeeze_zero_norm' (a := fun x : ℝ => |x|)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    rw [slope_def_field, h0, sub_zero, sub_zero, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr hx0)]
    calc |f x| ≤ x ^ 2 := hf x
      _ = |x| * |x| := by rw [abs_mul_abs_self, sq]
  · have h1 : Filter.Tendsto (fun x : ℝ => |x|) (nhds 0) (nhds 0) := by
      simpa using continuous_abs.tendsto (0 : ℝ)
    exact h1.mono_left nhdsWithin_le_nhds
