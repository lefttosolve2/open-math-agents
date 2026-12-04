import OMAStatements.S_mse_3294402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3294402.main := by
  intro x m h
  have key : ∀ a b : ZMod 3, (a - 1) ^ 2 + a ^ 2 + (a + 1) ^ 2 ≠ b ^ 2 := by decide
  have h' := congrArg (fun t : ℤ => (t : ZMod 3)) h
  push_cast at h'
  exact key _ _ h'
