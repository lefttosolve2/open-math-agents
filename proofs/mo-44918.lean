import OMAStatements.S_mo_44918
import Mathlib

/-!
# Proof of MO 44918: Transitivity of the algebra norm in a finite free tower

Directly invokes Mathlib's transitivity theorem `Algebra.norm_norm` for the scalar tower
`C → B → A` of finite free commutative algebras.
-/

theorem OMA.solution : type_of% @OMA.S_mo_44918.main := by
  intro C B A _ _ _ _ _ _ _ _ _ _ _ a
  rw [Algebra.norm_norm]
