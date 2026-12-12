import OMAStatements.S_mse_46734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_46734.main := by
  intro n hn
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    interval_cases n <;> norm_num at h
  · intro h7
    clear hn
    induction n, h7 using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ]
      omega
