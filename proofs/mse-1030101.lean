import OMAStatements.S_mse_1030101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1030101.main := by
  intro n
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    interval_cases n <;> norm_num at h
  · intro h
    induction n, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h4 : 0 < 4 ^ k := by positivity
      have h3 : 0 < 3 ^ k := by positivity
      have h2 : 0 < 2 ^ k := by positivity
      rw [pow_succ, pow_succ, pow_succ, pow_succ]
      linarith
