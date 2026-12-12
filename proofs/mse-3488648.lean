import OMAStatements.S_mse_3488648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3488648.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith [Nat.mul_le_mul_right (m ^ 2) hm, Nat.mul_le_mul_right m hm]
