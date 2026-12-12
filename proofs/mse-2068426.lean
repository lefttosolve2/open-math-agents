import OMAStatements.S_mse_2068426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2068426.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 3 n]
    nlinarith [Nat.mul_le_mul_right (n ^ 2) hn, Nat.mul_le_mul_right n hn]
