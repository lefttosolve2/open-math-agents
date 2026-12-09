import OMAStatements.S_mse_1495047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1495047.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have h1 : m ^ (m - 3) ≤ (m + 1) ^ (m - 3) := Nat.pow_le_pow_left (by omega) _
    rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ, Nat.factorial_succ]
    calc (m + 1) * m.factorial ≤ (m + 1) * (m + 1) ^ (m - 3) := Nat.mul_le_mul_left _ (le_trans ih h1)
      _ = (m + 1) ^ (m - 3) * (m + 1) := by ring
