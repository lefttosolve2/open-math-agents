import OMAStatements.S_mse_3207177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3207177.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hp : 0 < 5 ^ (2 * k) := by positivity
    have e : 5 ^ (2 * (k + 1)) = 25 * 5 ^ (2 * k) := by ring
    rw [e]
    omega
