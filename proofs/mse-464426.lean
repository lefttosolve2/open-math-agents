import OMAStatements.S_mse_464426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_464426.main := by
  have hf : HasDerivAt (fun x : ℝ => x ^ (1 / 5 : ℝ)) ((1 / 5 : ℝ) * (1 : ℝ) ^ ((1 / 5 : ℝ) - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hg : HasDerivAt (fun x : ℝ => x ^ (1 / 3 : ℝ)) ((1 / 3 : ℝ) * (1 : ℝ) ^ ((1 / 3 : ℝ) - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  rw [hasDerivAt_iff_tendsto_slope] at hf hg
  rw [Real.one_rpow, mul_one] at hf hg
  have h := hf.div hg (by norm_num)
  have e : (1 / 5 : ℝ) / (1 / 3) = 3 / 5 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx1 : x ≠ 1 := hx
  show slope (fun x : ℝ => x ^ (1 / 5 : ℝ)) 1 x / slope (fun x : ℝ => x ^ (1 / 3 : ℝ)) 1 x = (x ^ (1 / 5 : ℝ) - 1) / (x ^ (1 / 3 : ℝ) - 1)
  simp only [slope_def_field, Real.one_rpow]
  rw [div_div_div_cancel_right₀ (sub_ne_zero.mpr hx1)]
