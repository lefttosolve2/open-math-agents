import OMAStatements.S_mse_586861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_586861.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, show k + 1 + 2 = (k + 2) + 1 by ring, pow_succ]
    omega
