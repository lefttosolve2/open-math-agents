import OMAStatements.S_mse_1172776
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1172776.main := by
  intro n
  have hall : ∀ x : ZMod 10, x ^ 2 ≠ 2 ∧ x ^ 2 ≠ 3 := by decide
  constructor
  · intro h
    have h' := (ZMod.intCast_eq_intCast_iff (n ^ 2) 2 10).mpr h
    push_cast at h'
    exact (hall n).1 h'
  · intro h
    have h' := (ZMod.intCast_eq_intCast_iff (n ^ 2) 3 10).mpr h
    push_cast at h'
    exact (hall n).2 h'
