import OMAStatements.S_mse_461037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_461037.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e1 : 3 ^ (2 * (n + 1) + 1) = 9 * 3 ^ (2 * n + 1) := by ring
    have e2 : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
    rw [e1, e2]
    omega
