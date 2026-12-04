import OMAStatements.S_mse_350675
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_350675.main := by
  intro n
  have h : n ^ 5 % 5 = n % 5 := by
    rw [Nat.pow_mod]
    have hr : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
    generalize n % 5 = r at hr ⊢
    interval_cases r <;> norm_num
  omega
