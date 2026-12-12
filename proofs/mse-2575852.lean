import OMAStatements.S_mse_2575852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2575852.main := by
  have hd := ((Real.hasDerivAt_exp 0).const_add 1).log (by positivity)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have key : Filter.Tendsto (fun t : ℝ => t⁻¹ * (Real.log (1 + Real.exp t) - Real.log 2)) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
    convert hd using 2
    · first
      | (norm_num; done)
      | simp
      | norm_num
    · first
      | (norm_num; done)
      | simp
      | norm_num
  refine key.congr (fun t => ?_)
  first
  | rw [inv_mul_eq_div]
  | ring
