import OMAStatements.S_mse_2304548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2304548.main := by
  refine ⟨0, ?_⟩
  simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 < 1)
