import OMAStatements.S_mse_1943224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1943224.main := by
  intro f _ hf
  refine ⟨deriv f 0, f 0, fun x => ?_⟩
  have h := hf 0 x
  rw [zero_add] at h
  linarith
