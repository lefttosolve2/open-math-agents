import OMAStatements.S_mse_1045712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1045712.main := by
  have hc : Continuous (fun x : ℝ => Real.sqrt (3 * x ^ 2 + 4)) := by
    first
      | fun_prop
      | exact ((continuous_const.mul (continuous_pow 2)).add continuous_const).sqrt
  have h : Filter.Tendsto (fun x : ℝ => Real.sqrt (3 * x ^ 2 + 4)) (nhds 0) (nhds (Real.sqrt (3 * (0 : ℝ) ^ 2 + 4))) := hc.tendsto 0
  have e : Real.sqrt (3 * (0 : ℝ) ^ 2 + 4) = 2 := by
    rw [show (3 : ℝ) * 0 ^ 2 + 4 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rwa [e] at h
