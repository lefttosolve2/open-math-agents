import OMAStatements.S_mse_24262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_24262.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e : 3 ^ (4 * (k + 1) + 2) = 81 * 3 ^ (4 * k + 2) := by ring
    rw [e]
    omega
