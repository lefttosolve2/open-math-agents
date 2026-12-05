import OMAStatements.S_mse_3931938
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3931938.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => first | norm_num [Nat.factorial] | decide
  | succ k hk ih =>
    have h1 : 10 ≤ (2 * k + 1 + 1) * (2 * k + 1) := by nlinarith
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    calc 10 ^ k * 10 ≤ Nat.factorial (2 * k) * ((2 * k + 1 + 1) * (2 * k + 1)) := Nat.mul_le_mul ih h1
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * Nat.factorial (2 * k)) := by ring
