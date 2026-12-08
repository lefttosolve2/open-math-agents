import OMAStatements.S_mse_184609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_184609.main := by
  intro n
  rw [Nat.pow_mod]
  have h := Nat.mod_lt n (show 10 > 0 by norm_num)
  generalize n % 10 = r at h ⊢
  interval_cases r <;> norm_num
