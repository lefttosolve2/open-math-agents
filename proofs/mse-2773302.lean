import OMAStatements.S_mse_2773302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2773302.main := by
  intro x y h
  have h3 := congrArg (fun z : ℤ => (z : ZMod 3)) h
  push_cast at h3
  exact (by decide : ∀ a b : ZMod 3, a ^ 4 + 3 * b ^ 4 ≠ 131) _ _ h3
