import OMAStatements.S_mse_1256761
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1256761.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hle : 2 ^ n ≤ 8 ^ n := Nat.pow_le_pow_left (by norm_num) n
    rw [pow_succ, pow_succ]
    generalize 8 ^ n = X at ih hle ⊢
    generalize 2 ^ n = Y at ih hle ⊢
    omega
