import OMAStatements.S_mse_4247041
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4247041.main := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_rpow_div ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with x hx
    have hp : (0 : ℝ) < 2 * x + 1 := by linarith
    have hb : 1 ≤ x ^ 2 / (2 * x + 1) := by
      rw [le_div_iff₀ hp]
      nlinarith
    exact Real.one_le_rpow hb (div_nonneg zero_le_one (by linarith))
  · filter_upwards [Filter.eventually_ge_atTop 3] with x hx
    have hp : (0 : ℝ) < 2 * x + 1 := by linarith
    have hb : x ^ 2 / (2 * x + 1) ≤ x := by
      rw [div_le_iff₀ hp]
      nlinarith
    exact Real.rpow_le_rpow (div_nonneg (sq_nonneg x) hp.le) hb (div_nonneg zero_le_one (by linarith))
