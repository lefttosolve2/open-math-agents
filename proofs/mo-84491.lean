import OMAStatements.S_mo_84491
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84491.main := by
  constructor
  · have h2 : (2 : MvPolynomial (Fin 3) (ZMod 2)) = 0 :=
      CharP.cast_eq_zero (MvPolynomial (Fin 3) (ZMod 2)) 2
    ring_nf
    simp [h2]
  · intro a b c
    have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
    ring_nf
    simp [h2]
