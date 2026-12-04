import OMAStatements.S_mse_597484
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_597484.main := by
  intro a h1 hrec n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [h1]
    norm_num
  | succ k hk ih =>
    rw [hrec k hk, pow_succ]
    linarith
