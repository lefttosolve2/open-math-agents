import OMAStatements.S_mse_121721
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_121721.main := by
  have hd := Real.hasDerivAt_arctan 0
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have key : Filter.Tendsto (fun t : ℝ => t⁻¹ * Real.arctan t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    convert hd using 2
    · simp
    · norm_num
  have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
    nhdsWithin_mono _ (fun x hx => (show (0 : ℝ) < x from hx).ne')
  refine (key.mono_left hsub).congr (fun t => ?_)
  first
  | rw [inv_mul_eq_div]
  | ring
