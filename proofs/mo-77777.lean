import OMAStatements.S_mo_77777
import Mathlib

open OMA.S_mo_77777

theorem OMA.solution : type_of% @OMA.S_mo_77777.main := by
  intro a n x _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [pow_one, sub_sub_cancel]
    rw [← pow_mul, ← pow_succ]
