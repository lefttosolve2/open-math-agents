import OMAStatements.S_mse_4773100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4773100.main := by
  intro n hn
  clear hn
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_choose_two]
    push_cast
    ring
