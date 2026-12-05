import OMAStatements.S_mse_2691514
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2691514.main := by
  intro x y h
  have h4 := congrArg (fun z : ℤ => (z : ZMod 4)) h
  push_cast at h4
  exact (by decide : ∀ a b : ZMod 4, a ^ 2 - 37 * b ^ 2 ≠ 2) _ _ h4
