import OMAStatements.S_mse_2531542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2531542.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m), Nat.factorial_succ m]
    have h2 : (m + 1) ^ 2 * Nat.factorial m ^ 2 < (m + 1) ^ 2 * Nat.factorial (2 * m) := mul_lt_mul_of_pos_left ih (by positivity)
    have h3 : (m + 1) ^ 2 ≤ (2 * m + 1 + 1) * (2 * m + 1) := by nlinarith
    have h4 : (m + 1) ^ 2 * Nat.factorial (2 * m) ≤ (2 * m + 1 + 1) * (2 * m + 1) * Nat.factorial (2 * m) := Nat.mul_le_mul h3 le_rfl
    calc ((m + 1) * Nat.factorial m) ^ 2 = (m + 1) ^ 2 * Nat.factorial m ^ 2 := by ring
      _ < (m + 1) ^ 2 * Nat.factorial (2 * m) := h2
      _ ≤ (2 * m + 1 + 1) * (2 * m + 1) * Nat.factorial (2 * m) := h4
      _ = (2 * m + 1 + 1) * ((2 * m + 1) * Nat.factorial (2 * m)) := by ring
