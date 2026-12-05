import OMAStatements.S_mse_382295
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_382295.main := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).tendsto_sum_nat
  have e : ((1 : ℝ) - 1 / 4)⁻¹ = 4 / 3 := by norm_num
  rw [e] at h
  exact (Filter.tendsto_add_atTop_iff_nat 1).mpr h
