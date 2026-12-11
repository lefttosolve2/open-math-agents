import OMAStatements.S_mse_1043350
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1043350.main := by
  intro C _
  have h : Cardinal.mk C * Cardinal.mk C = Cardinal.mk C :=
    Cardinal.mul_eq_self (Cardinal.infinite_iff.1 inferInstance)
  exact Cardinal.eq.1 (by first | (rw [Cardinal.mk_prod]; exact h.symm) | (rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]; exact h.symm) | simpa using h.symm)
