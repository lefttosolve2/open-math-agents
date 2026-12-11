import OMAStatements.S_mse_1695033
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1695033.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    generalize 3 ^ n = x at *
    omega
