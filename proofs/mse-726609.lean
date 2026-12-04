import OMAStatements.S_mse_726609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_726609.main := by
  intro n
  constructor
  · intro h hn
    subst hn
    norm_num at h
  · intro hn
    rcases (show n ≤ 2 ∨ 4 ≤ n by omega) with h | h
    · interval_cases n <;> norm_num
    · clear hn
      induction n, h using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have e : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
        rw [e]
        nlinarith [ih, Nat.mul_le_mul_left (k * k) hk, Nat.mul_le_mul_left k hk]
