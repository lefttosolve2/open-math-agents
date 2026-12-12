import OMAStatements.S_mse_4086782
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4086782.main := by
  intro n hn x hx
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h0 : 0 ≤ x - 1 := by linarith
    have hk1 : 1 ≤ x ^ k := one_le_pow₀ hx
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih h0]
