import OMAStatements.S_mo_509819
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_509819.main := by
  intro n
  first
    | exact inferInstance
    | exact MvPolynomial.isNoetherianRing_fin
