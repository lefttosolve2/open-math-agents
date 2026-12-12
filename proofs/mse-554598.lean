import OMAStatements.S_mse_554598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_554598.main := by
  intro n hn
  have hn4 : 4 ≤ n := hn
  clear hn
  induction n, hn4 using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ]
    have h1 : m + 1 ≤ m ^ 2 := by nlinarith
    have h2 : (m + 1) * m ^ 2 < (m + 1) * Nat.factorial m := mul_lt_mul_of_pos_left ih (by omega)
    have h3 : (m + 1) * (m + 1) ≤ (m + 1) * m ^ 2 := Nat.mul_le_mul le_rfl h1
    nlinarith [h2, h3]
