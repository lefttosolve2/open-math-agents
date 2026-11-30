import OMAStatements.S_mo_125470
import Mathlib

open OMA.S_mo_125470

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by
  intro G _ _
  constructor
  · intro h x y
    have := h (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at this
    exact MonoidAlgebra.single_left_injective one_ne_zero this
  · intro h a b
    letI : CommGroup G := { ‹Group G› with mul_comm := h }
    exact mul_comm a b
