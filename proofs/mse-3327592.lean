import OMAStatements.S_mse_3327592
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3327592.main := by
  intro n hn
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have key : ∀ m : ℕ, 12 ≤ m → 5 ^ m < Nat.factorial m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num [Nat.factorial]
      | succ k hk ih =>
        rw [pow_succ, Nat.factorial_succ]
        have h5 : 5 * Nat.factorial k ≤ (k + 1) * Nat.factorial k :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
    have := key n (by omega)
    omega
  · intro h
    interval_cases n <;> norm_num [Nat.factorial]
