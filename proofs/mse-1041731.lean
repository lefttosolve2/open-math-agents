import OMAStatements.S_mse_1041731
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1041731.main := by
  intro A _
  have h1 : Cardinal.aleph0 ≤ Cardinal.mk A := Cardinal.infinite_iff.1 inferInstance
  have h2 : Cardinal.mk Bool ≤ Cardinal.mk A := by
    rw [Cardinal.mk_bool]
    have : (2 : Cardinal) < Cardinal.aleph0 := by exact_mod_cast Cardinal.nat_lt_aleph0 2
    exact this.le.trans h1
  have h3 := Cardinal.mul_eq_left h1 h2 (by simp)
  exact Cardinal.eq.1 (by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]; exact h3)
