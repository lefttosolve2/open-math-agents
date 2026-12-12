import OMAStatements.S_mse_282339
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_282339.main := by
  intro z hz
  have hd := (Real.hasStrictDerivAt_const_rpow hz 0).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have key : Filter.Tendsto (fun t : ℝ => t⁻¹ * (z ^ t - 1)) (nhdsWithin 0 {0}ᶜ) (nhds (Real.log z)) := by
    convert hd using 2
    · simp
    · simp
  have h1 : Filter.Tendsto (fun ω : ℝ => ω⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsWithin_mono _ (fun x hx => (show (0 : ℝ) < x from hx).ne'))
  have h2 := key.comp h1
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with ω hω
  show ω⁻¹⁻¹ * (z ^ ω⁻¹ - 1) = ω * (z ^ (1 / ω) - 1)
  rw [inv_inv, one_div]
