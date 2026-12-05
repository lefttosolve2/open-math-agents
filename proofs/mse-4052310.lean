import OMAStatements.S_mse_4052310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4052310.main := by
  refine ⟨by ring, fun x hx => ?_, fun x hx => ?_⟩
  · nlinarith [sq_nonneg (x - 1)]
  · nlinarith [sq_nonneg (x - 3)]
