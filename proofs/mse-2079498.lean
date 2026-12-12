import OMAStatements.S_mse_2079498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2079498.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e1 : 2 ^ (3 * (n + 1) + 1) = 8 * 2 ^ (3 * n + 1) := by ring
    have e2 : 5 ^ (2 * (n + 1) + 1) = 25 * 5 ^ (2 * n + 1) := by ring
    rw [e1, e2]
    omega
