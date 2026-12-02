import OMAStatements.S_mse_1375015
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1375015.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.Icc_self]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring
