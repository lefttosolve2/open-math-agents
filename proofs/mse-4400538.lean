import OMAStatements.S_mse_4400538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4400538.main := by
  intro n m h
  have h3 : 10 ^ n % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hm : m ^ 2 % 3 = 0 ∨ m ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have hr := Nat.mod_lt m (show 3 > 0 by norm_num)
    generalize m % 3 = r at hr ⊢
    interval_cases r <;> decide
  generalize m ^ 2 = A at h hm
  generalize 10 ^ n = B at h h3
  omega
