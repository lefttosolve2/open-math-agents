import OMAStatements.S_mo_228295
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228295.main := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring
