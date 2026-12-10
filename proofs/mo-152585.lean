import OMAStatements.S_mo_152585
import Mathlib

open OMA.S_mo_152585 

theorem OMA.solution : type_of% @OMA.S_mo_152585.main := fun n => Polynomial.natDegree_cyclotomic n ℚ
