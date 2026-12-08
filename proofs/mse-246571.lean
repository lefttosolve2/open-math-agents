import OMAStatements.S_mse_246571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_246571.main := by
  intro a
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul a).sin
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have key : Filter.Tendsto (fun t : ℝ => t⁻¹ * Real.sin (a * t)) (nhdsWithin 0 {0}ᶜ) (nhds a) := by
    convert hd using 2
    · simp
    · simp
  refine key.congr (fun t => ?_)
  first
  | rw [inv_mul_eq_div]
  | ring
