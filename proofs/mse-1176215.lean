import OMAStatements.S_mse_1176215
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1176215.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e1 : 3 ^ (3 * (n + 1) + 1) = 27 * 3 ^ (3 * n + 1) := by ring
    have e2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    rw [e1, e2]
    omega
