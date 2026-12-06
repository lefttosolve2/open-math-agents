import OMAStatements.S_mse_1712401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1712401.main := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat
  · exact Filter.Eventually.of_forall (fun n => one_div_nonneg.mpr (Nat.cast_nonneg _))
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    show (1 : ℝ) / (Nat.factorial n : ℝ) ≤ 1 / (n : ℝ)
    apply one_div_le_one_div_of_le (by exact_mod_cast hn)
    exact_mod_cast Nat.self_le_factorial n
