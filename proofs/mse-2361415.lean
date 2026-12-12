import OMAStatements.S_mse_2361415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2361415.main := by
  refine ⟨fun x => ?_, by norm_num, by norm_num⟩
  have hp : 0 < x ^ 2 + 1 := by positivity
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg (x + 1)]
  · rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg (x - 1)]
