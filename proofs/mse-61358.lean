import OMAStatements.S_mse_61358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_61358.main := by
  intro p g a b _
  rw [← Nat.pow_mod, ← Nat.pow_mod, ← pow_mul, ← pow_mul, mul_comm]
