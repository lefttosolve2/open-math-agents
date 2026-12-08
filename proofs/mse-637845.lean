import OMAStatements.S_mse_637845
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_637845.main := by
  have hd := (Real.hasDerivAt_cos 0).mul ((hasDerivAt_neg (0 : ℝ)).exp)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have key : Filter.Tendsto (fun t : ℝ => t⁻¹ * (Real.cos t * Real.exp (-t) - 1)) (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
    convert hd using 2
    · simp
    · simp
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [Real.exp_neg]
  first
  | (field_simp; ring)
  | field_simp
