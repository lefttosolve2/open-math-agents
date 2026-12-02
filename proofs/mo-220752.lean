import OMAStatements.S_mo_220752
import Mathlib

open OMA.S_mo_220752 

theorem OMA.solution : type_of% @OMA.S_mo_220752.main :=
  fun _ _ _ _ ho hd => dense_iInter_of_isOpen_nat ho hd
