import OMAStatements.S_mse_155599
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_155599.main := by
  intro m n hm hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.factorial_one, mul_one, Nat.factorial_succ m]
    have := Nat.factorial_pos m
    nlinarith
  | succ n hn ih =>
    rw [Nat.factorial_succ n, show m + (n + 1) = (m + n) + 1 by ring, Nat.factorial_succ (m + n)]
    have h1 := Nat.factorial_pos (m + n)
    nlinarith [mul_lt_mul_of_pos_left ih (Nat.succ_pos n)]
