import OMAStatements.S_mse_3727589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3727589.main := by
  intro x _
  unfold Nat.ModEq
  rw [Nat.mul_mod, Nat.pow_mod]
  have h := Nat.mod_lt x (show 11 > 0 by norm_num)
  interval_cases x % 11 <;> simp
