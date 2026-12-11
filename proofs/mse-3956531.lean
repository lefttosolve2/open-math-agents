import OMAStatements.S_mse_3956531
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3956531.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast
    have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
    rw [pow_succ (2 : ℤ) k]
    nlinarith
