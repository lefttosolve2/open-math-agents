import OMAStatements.S_mse_1175361
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1175361.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, show (4 : ℕ) ^ 2 = 16 by norm_num]
    omega
