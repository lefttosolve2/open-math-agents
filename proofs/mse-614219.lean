import OMAStatements.S_mse_614219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_614219.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    generalize 4 ^ n = X at ih h1 ⊢
    omega
