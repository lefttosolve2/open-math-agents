import OMAStatements.S_mse_223718
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_223718.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    have h0 : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk
    have h1 : k + 1 ≤ k ^ 2 := by nlinarith
    have h2 : k + 1 ≤ Nat.factorial k := le_trans h1 ih
    calc (k + 1) ^ 2 = (k + 1) * (k + 1) := sq _
      _ ≤ (k + 1) * Nat.factorial k := Nat.mul_le_mul_left _ h2
