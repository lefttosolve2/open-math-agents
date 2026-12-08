import OMAStatements.S_mse_1349811
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1349811.main := by
  have h2 := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)
  have h3 := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)
  have h := h2.div h3 (by norm_num)
  rw [show (1 - (1 / 2 : ℝ))⁻¹ / (1 - 1 / 3)⁻¹ = 4 / 3 by norm_num] at h
  exact h
