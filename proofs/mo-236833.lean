import OMAStatements.S_mo_236833
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_236833.main := by
  intro R _ p y z h n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_add, h n, add_zero, pow_succ, mul_assoc]
