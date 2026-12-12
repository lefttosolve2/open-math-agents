import OMAStatements.S_mse_1264164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1264164.main := by
  intro k
  rw [Nat.mul_mod, Nat.add_mod]
  have h := Nat.mod_lt k (show 10 > 0 by norm_num)
  generalize k % 10 = r at h ⊢
  interval_cases r <;> decide
