import OMAStatements.S_mse_404161
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_404161.main := by
  intro m
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    rw [Nat.pow_mod] at h2
    have hr := Nat.mod_lt m (show 10 > 0 by norm_num)
    generalize m % 10 = r at h2 hr ⊢
    interval_cases r <;> first | (norm_num at h2; done) | norm_num
  · intro h n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      rcases h with h | h | h | h <;> rw [h]
