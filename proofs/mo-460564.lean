import OMAStatements.S_mo_460564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460564.main := by
  intro n
  first
    | exact inferInstance
    | exact MvPolynomial.isNoetherianRing_fin
