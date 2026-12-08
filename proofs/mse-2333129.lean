import OMAStatements.S_mse_2333129
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2333129.main := by
  have hc : Continuous (fun x : ℝ => Real.sqrt (x ^ 2 + 9) + 3) := by fun_prop
  have h9 : Real.sqrt ((0 : ℝ) ^ 2 + 9) + 3 = 6 := by
    rw [show (0 : ℝ) ^ 2 + 9 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h : Filter.Tendsto (fun x : ℝ => Real.sqrt (x ^ 2 + 9) + 3) (nhds 0) (nhds 6) := by
    rw [← h9]
    exact hc.tendsto 0
  have hg := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (nhds 0) (nhds 1)).div h (by norm_num)
  refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ x ^ 2 + 9 by positivity)
  have hpos : 0 < Real.sqrt (x ^ 2 + 9) + 3 := by linarith [Real.sqrt_nonneg (x ^ 2 + 9)]
  show 1 / (Real.sqrt (x ^ 2 + 9) + 3) = (Real.sqrt (x ^ 2 + 9) - 3) / x ^ 2
  rw [div_eq_div_iff hpos.ne' (pow_ne_zero 2 hx0)]
  linear_combination (-1 : ℝ) * hs2
