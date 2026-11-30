import OMAStatements.S_mo_412045
import Mathlib

open OMA.S_mo_412045 in
theorem OMA.solution : type_of% @OMA.S_mo_412045.main := by
  intro a b c d ha hc n x
  have key : ∀ y, affcomm a b c d y = y + (a * d + b - d - b * c) / (a * c) := by
    intro y
    unfold affcomm
    field_simp
    ring
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, key]
    push_cast
    ring
