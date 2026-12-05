import OMAStatements.S_mo_125470
import Mathlib

open MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by
  intro G _ _
  constructor
  · intro h x y
    have he := h (MonoidAlgebra.single x (1 : ℂ)) (MonoidAlgebra.single y (1 : ℂ))
    rw [single_mul_single, single_mul_single, one_mul] at he
    by_contra hxy
    have hcoeff := congrArg (fun f : MonoidAlgebra ℂ G => f.coeff (x*y)) he
    simp [hxy, Ne.symm hxy] at hcoeff
  · intro h
    let : CommGroup G := { ‹Group G› with mul_comm := h }
    exact fun x y => mul_comm x y
