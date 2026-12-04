import OMAStatements.S_mse_1635471
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1635471.main := by
  refine ⟨5, fun x => ?_⟩
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]
