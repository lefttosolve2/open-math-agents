import OMAStatements.S_mse_981332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_981332.main := by
  have hc : ContinuousAt (fun x : ℝ => -1 / (3 + Real.sqrt (x + 5))) 4 := by
    apply ContinuousAt.div continuousAt_const
    · exact (continuous_const.add (Real.continuous_sqrt.comp (continuous_id.add continuous_const))).continuousAt
    · positivity
  have e9 : Real.sqrt ((4 : ℝ) + 5) = 3 := by
    rw [show (4 : ℝ) + 5 = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h := hc.tendsto
  beta_reduce at h
  rw [e9, show (-1 : ℝ) / (3 + 3) = -1 / 6 by norm_num] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 4))] with x hx4 hx0
  have hx' : x - 4 ≠ 0 := sub_ne_zero.mpr hx4
  have hx0' : 0 < x := hx0
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ x + 5)
  have hp : 0 < 3 + Real.sqrt (x + 5) := by positivity
  show -1 / (3 + Real.sqrt (x + 5)) = (3 - Real.sqrt (x + 5)) / (x - 4)
  rw [div_eq_div_iff hp.ne' hx']
  linear_combination hs
