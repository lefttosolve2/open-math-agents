import OMAStatements.S_mse_600672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_600672.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e : (7 : ℤ) ^ (2 * (k + 1)) = 49 * 7 ^ (2 * k) := by ring
    rw [e]
    push_cast
    omega
