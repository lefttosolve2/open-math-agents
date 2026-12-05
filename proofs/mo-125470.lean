import OMAStatements.S_mo_125470
import Mathlib

/-!
Forward: compare the products of the basis elements `single x 1` and `single y 1`.
Backward: the group is then commutative, so the monoid algebra is a commutative ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by
  intro G _ _
  constructor
  · intro h x y
    have h1 := h (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one] at h1
    exact (MonoidAlgebra.single_left_inj one_ne_zero).1 h1
  · intro h a b
    let _ : CommGroup G := { ‹Group G› with mul_comm := h }
    exact mul_comm a b
