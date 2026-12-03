import OMAStatements.S_mse_1886225
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1886225.main := by
  intro x y h
  have h3 : ((12 * x ^ 2 - y ^ 2 : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) := by rw [h]
  push_cast at h3
  generalize (x : ZMod 3) = a at h3
  generalize (y : ZMod 3) = b at h3
  revert a b
  decide
