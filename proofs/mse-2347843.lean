import OMAStatements.S_mse_2347843
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2347843.main := by
  intro b
  have h : HasDerivAt (fun x : ℝ => x ^ b) (b * (1 : ℝ) ^ (b - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one] at h
  refine (hasDerivAt_iff_tendsto_slope.mp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp only [slope_def_field, Real.one_rpow]
