import OMAStatements.S_mse_2153130
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2153130.main := by
  rintro ⟨a, b, h⟩
  have h3 := congrArg (fun t : ℤ => (t : ZMod 3)) h
  push_cast at h3
  revert h3
  generalize (a : ZMod 3) = u
  generalize (b : ZMod 3) = v
  revert u v
  decide
