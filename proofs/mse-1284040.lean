import OMAStatements.S_mse_1284040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1284040.main := by
  intro a h1 hrec n hn
  induction n, hn using Nat.le_induction with
  | base => rw [h1]; norm_num
  | succ m hm ih =>
    rw [hrec (m + 1) (by omega), Nat.add_sub_cancel, ih]
    push_cast
    ring
