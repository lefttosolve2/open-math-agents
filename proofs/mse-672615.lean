import OMAStatements.S_mse_672615
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_672615.main := by
  intro n m h
  have h3 := congrArg (Nat.cast : ℕ → ZMod 3) h
  push_cast at h3
  generalize (m : ZMod 3) = x at h3
  generalize (n : ZMod 3) = y at h3
  revert x y
  decide
