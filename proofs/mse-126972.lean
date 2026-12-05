import OMAStatements.S_mse_126972
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_126972.main := by
  intro x y z h
  have h3 := congrArg (fun t : ℤ => (t : ZMod 3)) h
  push_cast at h3
  exact (by decide : ∀ a b c : ZMod 3, 3 * a ^ 2 + 2 ≠ b ^ 2 + 6 * c ^ 3) _ _ _ h3
