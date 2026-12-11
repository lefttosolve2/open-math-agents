import OMAStatements.S_mse_3148196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3148196.main := by
  intro b h1 hr n hn
  induction n, hn using Nat.le_induction with
  | base => rw [h1]; norm_num
  | succ k hk ih =>
    rw [hr (k + 1) (by omega), show k + 1 - 1 = k by omega, ih]
    ring
