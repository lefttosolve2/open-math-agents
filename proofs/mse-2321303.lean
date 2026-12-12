import OMAStatements.S_mse_2321303
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2321303.main := by
  intro a b ha hb
  have hpos : ∀ x : ℝ, 0 < a * x ^ 2 + b := fun x => by nlinarith [mul_nonneg ha.le (sq_nonneg x)]
  have hcont : Continuous (fun x : ℝ => 1 / Real.sqrt (a * x ^ 2 + b)) :=
    continuous_const.div (by fun_prop) (fun x => (Real.sqrt_pos.mpr (hpos x)).ne')
  refine hcont.uniformContinuous_of_tendsto_cocompact (x := 0) ?_
  have h1 : Filter.Tendsto (fun x : ℝ => a * ‖x‖ ^ 2 + b) (Filter.cocompact ℝ) Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ b
      (((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).const_mul_atTop ha)
  have h2 := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)
  refine h2.congr (fun x => ?_)
  simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs, one_div]
