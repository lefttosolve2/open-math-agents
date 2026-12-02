import OMAStatements.S_mo_475892
import Mathlib

open OMA.S_mo_475892 

theorem OMA.solution : type_of% @OMA.S_mo_475892.main :=
  fun _ M => Matrix.aeval_self_charpoly M
