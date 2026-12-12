import OMAStatements.S_mse_444222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_444222.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hp : 0 < 4 ^ k := by positivity
    rw [pow_succ]
    omega
