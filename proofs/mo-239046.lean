import OMAStatements.S_mo_239046
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have hc : Filter.Tendsto (fun r : ℝ => Real.cosh (r / 2)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun r => ?_)
      ((Real.tendsto_exp_atTop.comp (Filter.tendsto_id.atTop_div_const
        (by norm_num : (0:ℝ) < 2))).atTop_div_const (by norm_num : (0:ℝ) < 2))
    show Real.exp (r / 2) / 2 ≤ Real.cosh (r / 2)
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(r / 2))
    linarith
  have hinv : Filter.Tendsto (fun r : ℝ => (Real.cosh (r / 2))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hc
  have h4 : Filter.Tendsto (fun r : ℝ => ((Real.cosh (r / 2))⁻¹) ^ 4) Filter.atTop (nhds 0) := by
    simpa using hinv.pow 4
  refine h4.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with r hr
  have h1 : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
    rw [← Real.sinh_two_mul]
    congr 1
    ring
  have h2 : Real.sinh (r / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  have h3 : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [h1]
  congr 1
  field_simp
