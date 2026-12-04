import OMAStatements.S_mse_4490738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4490738.main := by
  intro X Y h
  have h' : ((X ^ 2 - 13 * Y ^ 2 : ℤ) : ZMod 13) = ((7 : ℤ) : ZMod 13) := by rw [h]
  push_cast at h'
  have h13 : (13 : ZMod 13) = 0 := by decide
  rw [h13, zero_mul, sub_zero] at h'
  have key : ∀ z : ZMod 13, z ^ 2 ≠ 7 := by decide
  exact key _ h'
