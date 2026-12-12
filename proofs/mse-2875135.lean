import OMAStatements.S_mse_2875135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2875135.main := by
  intro f T a hT h
  refine ⟨fun x => f x - a / T * x, fun x => ?_, fun x => by ring⟩
  show f (x + T) - a / T * (x + T) = f x - a / T * x
  rw [h x, mul_add, div_mul_cancel₀ a hT]
  ring
