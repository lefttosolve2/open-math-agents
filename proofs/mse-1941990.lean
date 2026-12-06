import OMAStatements.S_mse_1941990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1941990.main := by
  refine ⟨1, fun x => ?_⟩
  have hp : (0 : ℝ) < x ^ 2 + 1 := by positivity
  rw [abs_of_pos (by positivity), div_le_one hp]
  nlinarith [sq_nonneg x]
