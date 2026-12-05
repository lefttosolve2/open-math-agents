import OMAStatements.S_mo_239046
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have hcosh : Filter.Tendsto (fun r : ℝ => Real.cosh (r/2)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun r : ℝ => Real.exp (r/2) / 2) Filter.atTop Filter.atTop :=
      (Real.tendsto_exp_atTop.comp
        (Filter.tendsto_id.atTop_div_const two_pos)).atTop_div_const two_pos
    refine Filter.tendsto_atTop_mono (fun r => ?_) h1
    rw [Real.cosh_eq]
    have hp := Real.exp_pos (-(r/2))
    linarith
  have h2 : Filter.Tendsto (fun r : ℝ => ((Real.cosh (r/2))⁻¹) ^ 4) Filter.atTop (nhds 0) := by
    have h3 := (tendsto_inv_atTop_zero.comp hcosh).pow 4
    simpa using h3
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with r hr
  have hs : Real.sinh (r/2) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]
    linarith
  have hc : Real.cosh (r/2) ≠ 0 := (Real.cosh_pos _).ne'
  have e : Real.sinh r = 2 * Real.sinh (r/2) * Real.cosh (r/2) := by
    rw [← Real.sinh_two_mul]
    congr 1
    ring
  rw [e]
  congr 1
  field_simp
