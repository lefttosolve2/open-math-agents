import OMAStatements.S_mse_1475580
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1475580.main := by
  have h1 : Filter.Tendsto (fun x : ℝ => 5 / x) Filter.atBot (nhds 0) :=
    tendsto_const_nhds.div_atBot Filter.tendsto_id
  have h2 : Filter.Tendsto (fun x : ℝ => 5 / (Real.sqrt (4 - 5 / x) + 2)) Filter.atBot (nhds (5 / (Real.sqrt (4 - 0) + 2))) := by
    apply Filter.Tendsto.div tendsto_const_nhds _ (by positivity)
    exact ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub h1)).add tendsto_const_nhds
  have e : (5 : ℝ) / (Real.sqrt (4 - 0) + 2) = 5 / 4 := by
    rw [sub_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_lt_atBot 0] with x hx
  have hx0 : x ≠ 0 := hx.ne
  have hq : 0 ≤ 4 - 5 / x := by
    have : 5 / x < 0 := div_neg_of_pos_of_neg (by norm_num) hx
    linarith
  have e1 : (-x) ^ 2 * (4 - 5 / x) = 4 * x ^ 2 - 5 * x := by
    field_simp
  have hs : Real.sqrt (4 * x ^ 2 - 5 * x) = -x * Real.sqrt (4 - 5 / x) := by
    rw [← e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hsq := Real.sq_sqrt hq
  have hx5 : x * (5 / x) = 5 := mul_div_cancel₀ 5 hx0
  rw [hs, div_eq_iff (by positivity)]
  linear_combination x * hsq - hx5
