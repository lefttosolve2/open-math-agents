import OMAStatements.S_mse_209645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_209645.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [pow_succ, Nat.factorial_succ]
    have h3 : 3 * Nat.factorial k ≤ (k + 1) * Nat.factorial k :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
