import OMAStatements.S_mse_3489942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3489942.main := by
  intro n hn
  have h3 : ∀ m : ℕ, 3 ≤ m → 2 ^ (m + 1) < 3 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ 2 (k + 1), pow_succ 3 k]
      have hp : 0 < 3 ^ k := by positivity
      linarith
  calc 2 ^ (n + 1) < 3 ^ n := h3 n hn
    _ ≤ n ^ n := Nat.pow_le_pow_left hn n
