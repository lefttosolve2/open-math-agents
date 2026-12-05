import OMAStatements.S_mse_1919445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1919445.main := by
  intro a b ha hb
  rw [Nat.mul_mod]
  rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h, h'] <;> norm_num
