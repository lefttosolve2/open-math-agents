import OMAStatements.S_mse_2296968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2296968.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h2 : 2 * 2 ^ m ≤ m * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
    have h : 2 ^ m * 2 < m.factorial := by linarith
    rw [Nat.factorial_succ, pow_succ]
    exact Nat.mul_lt_mul_of_pos_left h (by omega)
