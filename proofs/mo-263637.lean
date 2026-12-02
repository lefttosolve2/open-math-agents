import OMAStatements.S_mo_263637
import Mathlib

open OMA.S_mo_263637 

theorem OMA.solution : type_of% @OMA.S_mo_263637.main :=
  fun _ _ _ _ ho hd => dense_iInter_of_isOpen_nat ho hd
