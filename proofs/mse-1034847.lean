import OMAStatements.S_mse_1034847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1034847.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    have h1 : n + 1 ≤ n ^ 2 := by nlinarith
    have h2 : n + 1 ≤ Nat.factorial n := h1.trans ih
    rw [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (n + 1) h2]
