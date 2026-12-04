import OMAStatements.S_mo_125470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by

  intro G _ _
  constructor
  · intro h x y
    have := h (MonoidAlgebra.of ℂ G x) (MonoidAlgebra.of ℂ G y)
    rw [← map_mul, ← map_mul] at this
    exact MonoidAlgebra.of_injective this
  · intro h a b
    letI : CommGroup G := { (inferInstance : Group G) with mul_comm := h }
    exact mul_comm a b
